module
public import Bridge.OrbitFrames

/-! Slotwise strictness in finite dimensions. The target of a dormant
slot is expressed in B L coordinates, not by a varying source flag. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Topology Isolate Module
open OAI.NumberTheory.Transcendence MumfordTate.Spec
variable {n : Type} [Fintype n] {q : ℕ} {k : ℕ → ℝ}
    {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}

def dormant (G : Filtration n) (π : Proj n q) (L : Lift n q)
    (M : Matrix (Fin q) n ℤ) (i : ℤ) : Submodule ℂ (Fin q → ℂ) :=
  ((G i).map π.toLinearMap).map (coord M L).mulVecLin

theorem Normal.dormant_lifts (h : Normal k B G π L) (j N : ℕ) (i : ℤ) :
    (dormant G π L (B j) i).map (right (B j) L).mulVecLin ≤ trimmed N G π L i := by
  rw [trimmed]
  split
  · exact le_top
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x,hx,(h.lift_eq j x).symm⟩

theorem Normal.dormant_dim (h : Normal k B G π L) (j : ℕ) (i : ℤ) :
    finrank ℂ (dormant G π L (B j) i) = finrank ℂ ((G i).map π.toLinearMap) := by
  have hi : Function.Injective (coord (B j) L).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (h.unit j))
  exact (((G i).map π.toLinearMap).equivMapOfInjective _ hi).finrank_eq.symm

variable [DecidableEq n] {H : Pairing n}

theorem Normal.dormant_maps (h : Normal k B G π L) (hg : H.Pure G) (j : ℕ) (i : ℤ) :
    (trimmed H.L G π L i).map (castB (B j)).mulVecLin ≤ dormant G π L (B j) i := by
  rw [trimmed,dormant]
  split
  next hi =>
    have ht : G i = ⊤ := eq_top_iff.mpr (hg.top ▸ hg.anti hi)
    have hs : Function.Surjective (coord (B j) L).mulVecLin :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (h.unit j))
    rw [ht,Submodule.map_top π.toLinearMap,LinearMap.range_eq_top.mpr h.surj,
      Submodule.map_top (coord (B j) L).mulVecLin,LinearMap.range_eq_top.mpr hs]
    exact le_top
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x,hx,coord_apply (B j) L x⟩

theorem Normal.dormant_index (h : Normal k B G π L) (hg : H.Pure G) (j N : ℕ) :
    0 ≤ indexSum N (dormant G π L (B j)) := by
  have hh := index_nonneg hg π.toLinearMap h.surj h.real N
  unfold indexSum at hh ⊢
  simp_rw [h.dormant_dim]
  exact hh

variable [NeZero q]

omit [DecidableEq n] in
theorem Normal.active_maps {e : n → ℤ} (j : ℕ) (h0 : B j 0 = e)
    (x : n → ℂ) (hx : (fun a => (e a : ℂ)) ⬝ᵥ x = 0) :
    (castB (B j) *ᵥ x) 0 = 0 := by
  change (fun a => (B j 0 a : ℂ)) ⬝ᵥ x = 0
  rwa [h0]

omit [DecidableEq n] in
theorem Normal.active_lifts (h : Normal k B G π L) {e : n → ℤ} (j : ℕ)
    (h0 : B j 0 = e) (x : Fin q → ℂ) (hx : x 0 = 0) :
    (fun a => (e a : ℂ)) ⬝ᵥ (right (B j) L *ᵥ x) = 0 := by
  rw [← h0]
  change (castB (B j) *ᵥ right (B j) L *ᵥ x) 0 = 0
  rwa [mulVec_mulVec,h.split j,one_mulVec]

end AbsoluteHodge.Bridge.OrbitFrame
