module
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell

/-! Relative acyclicity for a cube of complexes whose face restrictions
have extensions preserving vanishing on a prescribed set of other axes. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell ZArrow
set_option maxHeartbeats 1600000
variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
    {X : Cube ι ⥤ C} {P : Cᵒᵖ ⥤ Cx} {n m : ℤ}
abbrev more (a : Cube ι) (i : ι) : Cube ι := op (insert i a.unop)
abbrev step (a : Cube ι) (i : ι) : more a i ⟶ a := Cube.face (Finset.subset_insert _ _)
abbrev E (X : Cube ι ⥤ C) (P : Cᵒᵖ ⥤ Cx) (a : Cube ι) (q : ℤ) :=
  (P.obj (op (X.obj a))).E q
abbrev T (X : Cube ι ⥤ C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) := ((Cube.cell X).coh P).E n
def res (X : Cube ι ⥤ C) (P : Cᵒᵖ ⥤ Cx) (a : Cube ι) (i : ι) (q : ℤ) :
    E X P a q →+ E X P (more a i) q := (P.map (X.map (step a i)).op).f q

def CanLift (X : Cube ι ⥤ C) (P : Cᵒᵖ ⥤ Cx) : Prop :=
  ∀ (a : Cube ι) (i : ι), i ∉ a.unop → ∀ (q : ℤ) (x : E X P (more a i) q)
    (S : Finset ι), i ∉ S → (∀ j ∈ S, j ∉ a.unop → res X P (more a i) j q x = 0) →
    ∃ y : E X P a q, res X P a i q y = x ∧ ∀ j ∈ S, j ∉ a.unop → res X P a j q y = 0

def Clear (S : Finset ι) (x : T X P n) : Prop :=
  ∀ (a : Cube ι), (∃ i ∈ S, i ∈ a.unop) → ∀ q, x.val a q = 0

def Ambient (x : T X P n) : Prop :=
  ∀ (a : Cube ι), a.unop.Nonempty → ∀ q, x.val a q = 0

theorem sign_more {a : Cube ι} {i : ι} (h : i ∉ a.unop) :
    Cube.δ (more a i) a = Cube.sign (more a i) i := by
  have hδ := Cube.δ_erase (a := more a i) (i := i) (Finset.mem_insert_self ..)
  rw [show Cube.erase (more a i) i = a by
    exact congrArg op (Finset.erase_insert h)] at hδ
  exact hδ

theorem other {a b : Cube ι} {i : ι} (ha : i ∉ a.unop) (hb : b ≠ a) (h : Cube.δ (more a i) b ≠ 0) :
    i ∈ b.unop := by
  obtain ⟨j,hj,rfl⟩ := Cube.δ_support h
  by_cases e : j = i
  · subst j
    exact False.elim (hb (congrArg op (Finset.erase_insert ha)))
  exact Finset.mem_erase.mpr ⟨Ne.symm e,Finset.mem_insert_self ..⟩

theorem differential (h : m + 1 = n) (x : T X P m) (a : Cube ι) (i : ι) (hi : i ∉ a.unop)
    (z : ∀ b : Cube ι, i ∈ b.unop → ∀ q, x.val b q = 0) (q : ℤ) :
    (((Cube.cell X).coh P).d h x).val (more a i) q =
      Cube.sign (more a i) i • res X P a i q (x.val a q) := by
  rw [Cell.val_d,z (more a i) (Finset.mem_insert_self ..),map_zero,smul_zero,add_zero]
  change (∑ b : Cube ι, (act P (mapZ X (Cube.d (more a i) b))).f q (x.val b q)) = _
  rw [Fintype.sum_eq_single a]
  · rw [Cube.d_eq _ _ (step a i),sign_more hi,mapZ_zsmul,mapZ_of,map_zsmul,act_of]
    rfl
  · intro b hb
    by_cases hδ : Cube.δ (more a i) b = 0
    · simp [Cube.d_zero hδ]
    rw [z b (other hi hb hδ),map_zero]

theorem vanishes {S : Finset ι} {x : T X P m} (h : m + 1 = n) (hx : Clear S x)
    (hd : Ambient (((Cube.cell X).coh P).d h x)) (a : Cube ι) (q : ℤ)
    {j : ι} (hj : j ∈ S) (ha : j ∉ a.unop) :
    res X P a j q (x.val a q) = 0 := by
  have e := hd (more a j) ⟨j,Finset.mem_insert_self ..⟩ q
  rw [differential h x a j ha (fun b u => hx b ⟨j,hj,u⟩)] at e
  have g := congrArg (fun t => Cube.sign (more a j) j • t) e
  simpa only [smul_smul,Cube.sign_sq,one_smul,smul_zero] using g

#print axioms vanishes
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
