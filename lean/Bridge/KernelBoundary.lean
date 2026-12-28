module
public import Bridge.KernelClock
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
/-! The moving closed part is the intersection of the divided-difference
divisor with the original boundary. This equality holds also at t = 0. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Topology Polynomial Scheme.Hom Scheme.pt
open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti Disk.Nearby IteratedPeriods
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K}
    (I J : (family Y).X.IdealSheafData)

def seam : Set ((family Y).X.pt ℂ) :=
  {y | y.support ∈ I.support ∧ y.support ∈ J.support}

theorem seam_closed : IsClosed (seam I J) :=
  (I.support.isClosed.preimage continuous_support).inter
    (J.support.isClosed.preimage continuous_support)

theorem total_hit (y : (family Y).X.pt ℂ) :
    y ∈ range (incl I).pt ↔ y.support ∈ I.support := by
  rw [Scheme.Hom.ac_mem_range]
  have e := (incl I).support_ker
  rw [(incl I).isClosedMap.isClosed_range.closure_eq,
    show (incl I).ker = I from (family Y).ker_closedImm I] at e
  rw [← e]
  rfl

theorem seam_lift : seam I J ⊆ range (incl I).pt := fun y h => (total_hit I y).mpr h.1

theorem unit_at {Z : SchFT K[X]} {y : Z.X.pt ℂ} {z : ℂ} (e : Z.π.pt y = point s z)
    (p : K[X]) : IsUnit (Sp.raw p (Z.π y.support)) ↔ p.eval₂ s z ≠ 0 := by
  rw [← support_pt,e,← eval_ne_zero_iff,Sp.eval_raw,point,Sp.toRingHom_pt]
  rfl

variable {I J} {ι : Type} {D : ι → Y.X.IdealSheafData}
    {b g h : Y.X.Raw} {u : (family Y).X.Raw}

theorem moves [AnalyticMoves] (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    (l : ∀ x, J.stalk x = Ideal.span {slope Y b g h u x})
    (units : ∀ z, IsUnit (b z) ↔ ∀ i, z ∉ (D i).support)
    {y : (family Y).X.pt ℂ} (sn : (family Y).π.SNCAt y.support (combined J D)) :
    CanMove (family Y).π.pt (seam I J) y := by
  have eq : seam I J = {x : (family Y).X.pt ℂ | x.support ∈ J.support ∧
    ¬ ∀ i, x.support ∉ ((D i).comap (projY Y)).support} := by
    ext x
    change (x.support ∈ I.support ∧ x.support ∈ J.support) ↔ _
    simp only [mem_ofPred_eq]
    rw [and_comm]
    apply and_congr_right
    intro hx
    rw [mem_support_iff_stalk_ne_top,l,Ne,Ideal.span_singleton_eq_top,
      ← eval_ne_zero_iff,not_ne_iff] at hx
    rw [mem_support_iff_stalk_ne_top,e,Ne,Ideal.span_singleton_eq_top,
      ← eval_ne_zero_iff,factor,map_add,map_mul,hx,mul_zero,add_zero,
      eval_ne_zero_iff,isUnit_rawMap,units]
    simp only [support_comap]
    rfl
  rw [eq]
  exact sn.canMove (fun m => m none ∧ ¬ ∀ i, ¬ m (some i))

#print axioms moves
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
