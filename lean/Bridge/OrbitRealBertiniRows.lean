module
public import Bridge.OrbitRealCoefficient
public import Bridge.OrbitRealSliceJet

/-! Simultaneous choice of SNC sections and an open condition involving
all their coefficients. Different rows may use different line bundles. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Scheme.Hom
open OAI.NumberTheory.Transcendence LineBundle Filter

variable {𝕜 : Type} [Field 𝕜] {X : Scheme.{0}} {f : X ⟶ Sp 𝕜}
    {κ ι : Type} {D : κ → X.IdealSheafData}

theorem append [DecidableEq ι] {W : ι → X.IdealSheafData}
    {U : Finset ι} {i : ι} {I : X.IdealSheafData}
    (h : f.SNC (Option.elim · I (Sum.elim D (fun j : U => W j)))) :
    f.SNC (Sum.elim D (fun j : (insert i U : Finset ι) => Function.update W i I j)) := by
  let e : κ ⊕ ↥(insert i U : Finset ι) → Option (κ ⊕ ↥U)
    | .inl k => some (.inl k)
    | .inr j => if hj : j.val = i then none else
        some (.inr ⟨_,(Finset.mem_insert.mp j.property).resolve_left hj⟩)
  have he : Function.Injective e := by
    rintro (k|j) (k'|j')
    · simp [e]
    · by_cases hj : j'.val = i <;> simp [e,hj]
    · by_cases hj : j.val = i <;> simp [e,hj]
    · by_cases hj : j.val = i
      · by_cases hj' : j'.val = i
        · exact fun _ => congrArg Sum.inr (Subtype.ext (hj.trans hj'.symm))
        · simp [e,hj,hj']
      · by_cases hj' : j'.val = i
        · simp [e,hj,hj']
        · simp [e,hj,hj']
  convert h.restrict he using 1
  funext j
  rcases j with (k|j)
  · rfl
  · by_cases hj : j.val = i <;> simp [e,hj,Function.update_of_ne]

variable {η : ι → Type} [∀ i, Fintype (η i)] (f)
    (s : ∀ i, η i → X.Raw)

def row (c : (Σ i, η i) → 𝕜) (i : ι) : X.Raw :=
  ∑ j, f.spCoord (c ⟨i,j⟩) * s i j

variable [Infinite 𝕜] [QuasiCompact f] {L : ι → X.Line}

theorem partial_rows (h : f.SNC D)
    (hs : ∀ i j, (L i).Reg (s i j)) (hj : ∀ i x, f.JetSeparatesAt x (s i))
    (p : MvPolynomial (Σ i, η i) 𝕜) (hp : p ≠ 0) (U : Finset ι) :
    ∃ c, ∃ W : ι → X.IdealSheafData, MvPolynomial.eval c p ≠ 0 ∧
      f.SNC (Sum.elim D (fun j : U => W j)) ∧
      ∀ i ∈ U, ∀ x, (W i).stalk x = Ideal.span {row f s c i x} := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨c,hc⟩ := (eventually_eval_ne_zero hp).exists
    refine ⟨c,fun _ => ⊥,hc,?_,by simp⟩
    let e : κ ⊕ ↥(∅ : Finset ι) → κ := Sum.elim id isEmptyElim
    have he : Function.Injective e := by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl h
      · exact isEmptyElim j
      · exact isEmptyElim i
      · exact isEmptyElim i
    convert h.restrict he using 1
    funext j
    rcases j with (j|j)
    · rfl
    · exact isEmptyElim j
  | @insert i U hi ih =>
    obtain ⟨c,W,hc,hw,hgen⟩ := ih
    obtain ⟨a,ha,I,hI,h'⟩ := ((retain c i p hc).and
      (hw.bertini (reg_zero _) (hs i) (hj i))).exists
    refine ⟨restore c i a, Function.update W i I,ha,append h',?_⟩
    intro j hj0 x
    obtain rfl|hj' := Finset.mem_insert.mp hj0
    · simpa only [Function.update_self,zero_add,row,restore_row] using hI x
    · have ne : j ≠ i := by rintro rfl; exact hi hj'
      rw [Function.update_of_ne ne,hgen j hj' x]
      simp only [row,restore_other _ _ _ ne]

theorem rows [Fintype ι] (h : f.SNC D)
    (hs : ∀ i j, (L i).Reg (s i j)) (hj : ∀ i x, f.JetSeparatesAt x (s i))
    {Q : ((Σ i, η i) → 𝕜) → Prop} (hq : ∀ᶠ c in generalCoefficients (Σ i, η i) 𝕜, Q c) :
    ∃ c, ∃ W : ι → X.IdealSheafData, Q c ∧ f.SNC (Sum.elim D W) ∧
      ∀ i x, (W i).stalk x = Ideal.span {row f s c i x} := by
  obtain ⟨p,hp,hq⟩ := eventually_generalCoefficients.mp hq
  obtain ⟨c,W,hc,hw,hgen⟩ := partial_rows f s h hs hj p hp Finset.univ
  refine ⟨c,W,hq c hc,?_,fun i => hgen _ (Finset.mem_univ i)⟩
  let a : ι → ↥(Finset.univ : Finset ι) := fun i => ⟨i,Finset.mem_univ i⟩
  have ha : Function.Injective a := fun _ _ e => congrArg Subtype.val e
  convert hw.restrict (e := Sum.map (id : κ → κ) a)
    (Sum.map_injective.mpr ⟨Function.injective_id,ha⟩) using 1
  funext j
  cases j <;> rfl

end AbsoluteHodge.Bridge.Disk.Layers
