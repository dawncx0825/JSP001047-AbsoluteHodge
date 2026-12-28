module
public import Bridge.K1PanelOps
public import Bridge.K1IntegralPowers

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

/-- The presentation must be chosen before the samples and depth. -/
def Built (b : PairedAnnuli) (F : ThermalInput) {X : Safe F.C.mood}
    (f : ∀ z : F.ι → ℂ, (∀ i, z i ∈ b.shell) → I → Hall F.C X) : Prop :=
  ∃ P : Panel F X b, ∀ z hz (d : I), (∀ i, b.depth (z i) = d) → P.value z = (f z hz d).val

variable {f g : ∀ z : F.ι → ℂ, (∀ i, z i ∈ b.shell) → I → Hall F.C X}

lemma const_built {x : Hall F.C X} (h : x.val.Strict) :
    Built b F (fun _ _ _ => x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨Panel.base b p,fun z _ _ _ => (Panel.base_value p z).trans hp⟩

lemma Built.join (hf : Built b F f) (hg : Built b F g) :
    Built b F (fun z hz d => f z hz d ⊔ g z hz d) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P.glue Q,?_⟩
  intro z hz d hd
  rw [Panel.glue_value,hP z hz d hd,hQ z hz d hd]
  rfl

lemma Built.affine (hf : Built b F f) (a c : ℝ) :
    Built b F (fun z hz d => shift (f z hz d) (a + c * (d:ℝ))) := by
  obtain ⟨P,hP⟩ := hf
  let Q := P.adjust (fun i => tune b a c (F.b.t i))
    (fun i z => wave_ne b _ _ (F.b.t i) z) (fun i => wave_reg b _ _ (F.b.t i))
  refine ⟨Q,?_⟩
  intro z hz d hd
  exact (P.adjust_value (fun i => tune b a c (F.b.t i)) (fun i z => wave_ne b _ _ (F.b.t i) z) (fun i => wave_reg b _ _ (F.b.t i)) z (tune_limit F a c hz hd)).trans
    (congrArg (fun x => shift x (a + c * (d:ℝ))) (hP z hz d hd))

lemma range_join (x : ℕ → I → Hall F.C X)
    (h : ∀ i, Built b F (fun _ _ d => x i d)) (n : ℕ) :
    Built b F (fun _ _ d => (Finset.range (n+1)).sup' (by simp) (fun i => x i d)) := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    have eq (d : I) : (Finset.range (n+1+1)).sup' (by simp) (fun i => x i d) =
        x (n+1) d ⊔ (Finset.range (n+1)).sup' (by simp) (fun i => x i d) := by
      simp only [show Finset.range (n+1+1) = insert (n+1) (Finset.range (n+1)) from Finset.range_add_one,
        Finset.sup'_insert (show (Finset.range (n+1)).Nonempty by simp)]
    simp_rw [eq]
    exact (h (n+1)).join ih

lemma tooth (x y : Hall F.C X) (hx : x.val.Strict) (hy : y.val.Strict) (u : ℝ) :
    Built b F (fun _ _ d => shift x ((d:ℝ)*u) ⊓ shift y (((d:ℝ)-1)*u)) := by
  have h : (x ⊓ shift y (-u)).val.Strict := by
    rw [Zone.val_inf,Zone.val_shift]
    exact AmbientLattice.Valid.inf («σ»:=.strict) hx (AmbientLattice.Valid.shift hy _)
  have e (d : I) : shift (x ⊓ shift y (-u)) (0 + u * (d:ℝ)) =
      shift x ((d:ℝ)*u) ⊓ shift y (((d:ℝ)-1)*u) := by
    rw [shift_inf,shift_shift,zero_add,mul_comm u,show -u+(d:ℝ)*u = ((d:ℝ)-1)*u by ring]
  simp_rw [← e]
  exact (const_built h).affine 0 u

theorem build_mesh (p : ℕ) (δ : ℝ) (x y : Hall F.C X) (hx : x.val.Strict) (hy : y.val.Strict) :
    Built b F (fun _ _ d => mesh p δ x y d) :=
  range_join (fun i d => shift x ((d:ℝ)*(((i:ℝ)-p)*δ)) ⊓
    shift y (((d:ℝ)-1)*(((i:ℝ)-p)*δ))) (fun _ => tooth x y hx hy _) (2*p)

#print axioms build_mesh
end AbsoluteHodge.Bridge.K1.Grid
