module
public import Bridge.OffAdapted
public import Bridge.CuspPowerDetector

/-! Adapted charts for the original compactification at any marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic Form
open Disk.Shore Disk.Shore.Compact.Axis
set_option maxHeartbeats 1700000
variable {A : Type} [CommRing A] (F : Fiber A)
    [CManifold (F.X.pt F.s)] (P : LogPole (F.X.pt F.s)) (γ : Form (F.X.pt F.s))

theorem pole_on_axis (hp : ∀ y, P.r y = 0 ↔ y ∈ F.bdry)
    (p : F.X.pt F.s) (e : P.r p = 0) :
    ∃ i, p.val.support ∈ (F.M.D i).support := by
  have hb : p.val.support ∉ range F.M.j.hom := (hp p).mp e
  rw [F.M.range] at hb
  exact not_forall_not.mp hb

theorem adapted (hp : ∀ y, P.r y = 0 ↔ y ∈ F.bdry)
    (van : ∀ i, Disk.Shore.Compact.Axis.along F.M.cube F.s Cube.empty i γ = 0) (x : F.X.pt F.s) :
    ∃ (I : Type) (_ : Fintype I) (n : ℕ)
      (e : Chart (F.X.pt F.s) (Disk.Shore.SNC.Block I n)), x ∈ e.source ∧
      Disk.Shore.SNC.Adapted P γ e := by
  have : CManifold ((F.M.cube.obj Cube.empty).pt F.s) := inferInstanceAs (CManifold (F.X.pt F.s))
  exact Disk.Shore.SNC.adapted_of_axes F.M.isClosedCube F.M.snc P γ (F.pole_on_axis P hp) van x

#print axioms adapted
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
