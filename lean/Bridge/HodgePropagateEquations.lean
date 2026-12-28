module
public import Bridge.HodgePropagateSecond

/-! Propagation from a single Hodge germ using variation in local coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {D : Type} [TopologicalSpace D] [OpenLC D]
  {X : QP R} (hX : X.Proj) (σ : Param R D) (n p : ℤ)
local notation "T" => hX.woven.threaded σ

def condition (X : QP R) (σ : Param R D) (n p : ℤ) (w : D) (v : X.B (σ w) ℂ) : Prop :=
  (X.B (σ w) ℂ).part n v ∈ (X.MH (σ w)).F p

def HasCharts (X : QP R) (σ : Param R D) : Prop :=
  ∀ x, ∃ (U : Set ℂ) (_ : IsOpen U) (_ : SimplyConnectedSpace U)
    (i : U → D) (hi : IsLocalHomeomorph i) (z : U), i z = x ∧ Varies X (σ.pull i hi.continuous)

theorem equations (he : HasCharts X σ) :
    Equations ((T).transport ℂ) (condition X σ n p) := by
  intro x
  obtain ⟨U,hU,hc,i,hi,z,hz,hv⟩ := he x
  refine ⟨U,hU,hc,i,hi,z,hz,?_⟩
  intro s hs
  let τ := σ.pull i hi.continuous
  let := finite_slice X (τ z) n hX
  let E := Fin (Module.finrank ℂ ((X.B (τ z) ℂ).slice n)) → ℂ
  let e : (X.B (τ z) ℂ).slice n ≃ₗ[ℂ] E := (Module.finBasis ℂ _).equivFun
  obtain ⟨f,a,b⟩ := equation_on hX τ n p z e hU hv (coord hX τ n z e z (s z))
  refine ⟨E,_,_,inferInstance,f,a,?_⟩
  filter_upwards [b] with w hw
  obtain ⟨q⟩ := PathConnectedSpace.joined z w
  have eq : s w = X.motion τ ℂ q (s z) := by
    rw [← hs (.mk q), PathSys.comap_along, (T).transport_along, (T).motionQ_push]
    rfl
  have key := coord_first hX τ n p z e w (s w)
  have eq' : coord hX τ n z e w (s w) = coord hX τ n z e z (s z) := by
    rw [eq,parallel]
  rw [eq'] at key
  exact key.symm.trans hw

theorem propagate (he : HasCharts X σ) {x y : D} (v : X.B (σ x) ℂ)
    (hd : (X.B (σ x) ℂ).Deg n v)
    (h : Germ ((T).transport ℂ) (condition X σ n p) x v) (γ : PathQ x y) :
    (T).motionQ ℂ γ v ∈ (X.MH (σ y)).F p := by
  have q := along _ _ (equations hX σ n p he) v h γ
  unfold condition at q
  rwa [(T).transport_along, DG.Hom.part_apply₀, hd.eq] at q

end AbsoluteHodge.Bridge.Disk
