module
public import Bridge.OffRate
public import Bridge.CuspVariableCut

/-! The mask contains the two sections of the projective line. On its
complement only the vertical components of the special divisor remain. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory ProjectiveLine Set Filter Topology
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore
set_option maxHeartbeats 1800000
variable {A : Type} [CommRing A] {F : Fiber A} (M : F.Mask)

theorem Mask.vertical {x : F.total.pt F.s} (hx : x ∉ M.U) :
    ∀ᶠ y in 𝓝 x, y ∈ F.special → F.down.an F.s y ∈ F.bdry := by
  let V (i : Fin 2) := F.total.anSet F.s (chart F.X.X i)
  have op (i) : IsOpen (V i) := SFT.isOpen_anSet F.s (chart F.X.X i).isOpen
  have h₀ : x ∈ V 0 := by
    by_contra h
    exact hx (M.inside (M.pole h))
  have h₁ : x ∈ V 1 := by
    by_contra h
    apply hx
    apply M.zero
    rw [SFT.Hom.range_an]
    change x.val.support ∈ range (center F.X.X 0)
    rw [ProjectiveLine.range_zero]
    exact h
  filter_upwards [(op 0).eventually_mem h₀,(op 1).eventually_mem h₁] with y hy hz
  exact fun hs hin => hs ⟨⟨hin,hy⟩,hz⟩

variable [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)]
    (P : LogPole (F.X.pt F.s)) (hp : ∀ x, P.r x = 0 ↔ x ∈ F.bdry)
    {J : Type} {l : Filter J} [l.NeBot] {t : J → ℝ} {r : ℕ} {C : ℝ}
include hp in
theorem Mask.rate {x : F.total.pt F.s} {f : F.total.pt F.s → ℂ}
    (hf : HolAt f x) (hs : ∀ y, f y = 0 → y ∈ F.special)
    {ρ : J → F.total.pt F.s} (hρ : Tendsto ρ l (𝓝 x)) (ht : Tendsto t l atTop)
    (hr : r ≠ 0) (pc : 0 < C)
    (bound : ∀ᶠ j in l, ‖f (ρ j)‖ ≤ ‖Off.clock r (t j)‖ * C) (b : ℤ) :
    ∀ᶠ j in l, ρ j ∉ M.U → P.r (F.down.an F.s (ρ j)) ≤ t j ^ b := by
  by_cases hx : x ∈ M.U
  · exact (hρ.eventually (M.op.eventually_mem hx)).mono fun j h e => False.elim (e h)
  let g : F.total.pt F.s → ℂ := fun y => P.r (F.down.an F.s y)
  have hg : SmoothAt g x := (P.sm _).comp (smoothAtAn F.s F.down x)
  have zero : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 := by
    filter_upwards [M.vertical hx] with y hy h
    exact Complex.ofReal_eq_zero.mpr ((hp _).mpr (hy (hs y h)))
  filter_upwards [Off.rapid hf hg zero hρ ht hr pc bound b] with j hj _
  exact (Complex.re_le_norm (g (ρ j))).trans hj

#print axioms Mask.rate
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
