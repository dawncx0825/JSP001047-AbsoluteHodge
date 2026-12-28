module
public import Polar.Pair

/-! A primitive vector can be treated in the full space. The signed
definiteness test is needed only in the kernel of the Lefschetz map. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W} {l : Filter (GalAbs ℚ)}

theorem Duality.orbit_in_kernel (D : Duality X) (rule : Contractions X)
    {H : Subgroup (GalAbs ℚ)} (hH : X.Acts H)
    {L : V →ₗ[ℚ] W} (hl : 𝓝 1 ≤ l) (hL : X.Hom Y L l)
    (hp : ∀ y : ℂ ⊗[ℚ] V, L.baseChange ℂ y = 0 →
      y ∈ X.F 0 → changeV (starRingEnd ℂ) y ∈ X.F 0 → y ≠ 0 →
      extended ℂ D.form.toLinearMap (changeV (starRingEnd ℂ) y) y ≠ 0)
    (v : V) (hv : emb ℂ v ∈ X.F 0) (hlv : L v = 0) :
    (Set.range (fun g : H => X.ρ g.val (emb ℚ_[2] v))).Finite := by
  apply finite_of_local hH
  apply D.fixed_in rule v hv (LinearMap.ker (L.baseChange ℂ)) _ hp
  filter_upwards [hL.galC.filter_mono hl] with g hg
  rw [LinearMap.mem_ker, map_sub, hg, baseChange_emb, hlv, map_zero, map_zero, sub_zero]

end AbsoluteHodge.Polar
