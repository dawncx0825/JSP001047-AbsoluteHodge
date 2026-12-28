module
public import Bridge.MixedTarget
public import Bridge.LineDescent
public import Bridge.LinePullPoint
public import Bridge.LinePush

/-! Isolated Hodge points on a punctured affine line suffice. Extend
by zero on the remaining sheets before applying the arithmetic input. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell

def OpenLineIsolation : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ k],
    Algebra.trdeg ℚ k < ℵ₀ →
    ∀ (f : k[X]), f ≠ 0 → ∀ (s : k →+* ℂ) [OpenLC ((Sch.spec (punctured f)).pt s)]
      (Z : QP (Localization.Away f)) (hZ : Z.Proj)
      (x : (Sch.spec (punctured f)).pt s) (p : ℕ)
      (w : (Z.B x.1 ℚ).slice (2*(p:ℤ))),
    complexBetti w.val ∈ (Z.MH x.1).F p →
    ¬ Disk.Nonisolated ((hZ.woven.threaded (Param.spec (punctured f) s)).transport ℂ)
      (Disk.condition Z (Param.spec (punctured f) s) (2*(p:ℤ)) p) x (complexBetti w.val) →
    x.val (algebraMap k[X] (Localization.Away f) X) ∈ s.range

set_option maxHeartbeats 1000000 in
theorem isolated_of_open_line (h : OpenLineIsolation) : IsolatedDescent := by
  intro k _ _ _ _ hk R _ _ a _ _ hl s hop Z hZ x p w hw hn
  obtain ⟨f,b,hf,hb,rfl⟩ := hl
  have : IsDomain (Localization.Away f) := IsLocalization.Away.isDomain _ hf
  have hc := curve_isAffineCurve k (Localization.Away f)
  have hsm : Smooth (Sch.spec (punctured f)).scheme.hom := by
    have : SmoothOfRelativeDimension 1 (Sch.spec (punctured f)).scheme.hom := hc.smoothDim
    exact SmoothOfRelativeDimension.smooth 1 _
  have ha : (punctured f).Smooth := (Sch.smooth_spec_hom _).mp hsm
  let : OpenLC ((Sch.spec (punctured f)).pt s) :=
    inferInstanceAs (OpenLC ((QP.spec (punctured f) ha).space.pt s))
  let : OpenLC ((Sch.spec (b.comp (punctured f))).pt s) := hop
  let y := (Sch.specMap (a := punctured f) b rfl).app s x
  obtain ⟨v,hv,e⟩ := Disk.sheet_push b hb hZ x.val p w hw
  have hi := mt (Disk.restrict_nonisolated_rational b hb hZ (punctured f) s x p v w e) hn
  have hcoord := h k hk f hf s (Z.restrict b hb.etale.smooth_ET)
    (Disk.restrict_proj b hb hZ) y p v hv hi
  obtain ⟨z,hz⟩ := point_of_coordinate f y hcoord
  exact point_over_finite hb.finite x z hz

theorem open_line_lifts (hmix : Geo.Mixed) (h : OpenLineIsolation) : HasLifts :=
  mixed_lifts hmix (isolated_of_open_line h)

theorem open_line_target (hmix : Geo.Mixed) (pp : Deep.PP) [pp.Basic]
    (hm : M.Measures (Geometric pp) tateSys B.BAppend) (h : OpenLineIsolation) :
    JSP001047 := basic_target pp hm (open_line_lifts hmix h)

end AbsoluteHodge.Bridge
