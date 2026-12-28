module
public import Bridge.OrbitRealPowerShift

/-! Coincident parameter paths identify the two full marked systems and intertwine their changes of basis. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (Y : Output O P)
    (T : P.C.TangentialMarking)
    {J : Hall} {Q : O.D.Platform J} (Z : Output O Q)
    (U : Q.C.TangentialMarking)
    {c : Bubble O.σ} {r : ℕ}

theorem equate_loops {s t : P.C.W.Mark} {s' t' : Q.C.W.Mark}
    (p : Path s t) (p' : Path s' t') (e : P.C.W.loc s = P.C.W.loc t)
    (e' : Q.C.W.loc s' = Q.C.W.loc t')
    (eq : ∀ i, overMark P.M (p i) = overMark Q.M (p' i)) :
    ∃ L : (Fin Y.rank → ℚ) ≃ₗ[ℚ] (Fin Z.rank → ℚ),
      ∀ v, L ((Y.R.shift s t e).val *ᵥ v) = (Z.R.shift s' t' e').val *ᵥ L v := by
  let a := overMark P.M s
  have i : overMark P.M s = a := rfl
  have j : overMark Q.M s' = a := by simpa [a] using (eq 0).symm
  have m : overMark P.M t = a := congrArg (parameter P) e.symm
  have n : overMark Q.M t' = a := (congrArg (parameter Q) e'.symm).trans j
  let L := (columns P.M Y.m i).trans (columns Q.M Z.m j).symm
  have equal (v) : columns Q.M Z.m j (L v) = columns P.M Y.m i v :=
    (columns Q.M Z.m j).apply_symm_apply _
  have u : ((p.map (overMark P.M).continuous).cast i.symm m.symm) =
      ((p'.map (overMark Q.M).continuous).cast j.symm n.symm) :=
    Path.ext (funext eq)
  have finish (v) : columns P.M Y.m m v = columns Q.M Z.m n (L v) := by
    rw [← columns_path P.M Y.m i m p,← columns_path Q.M Z.m j n p',u,equal]
  refine ⟨L,fun v => (columns Q.M Z.m n).injective ?_⟩
  rw [← finish,columns_shift P.M Y.m Y.marked.toDefinesArithmeticTransport i m e,
    columns_shift Q.M Z.m Z.marked.toDefinesArithmeticTransport j n e',equal]

include Y Z in
theorem equally_wound (adm : Centered.Admits (Arc.wind c 1) (Cuts.stage P.C) P.χ)
    (branch : Centered.Admits (Arc.wind c r) (Cuts.stage Q.C) Q.χ)
    {z : ℂ} (s : P.C.Good H.zero (z*r)) (t : Q.C.Good J.zero (z*1)) :
    overMark P.M (T.atZ H.zero (z*r)) = overMark Q.M (U.atZ J.zero (z*1)) := by
  obtain ⟨_,a⟩ := marked_parameter Y T adm s
  obtain ⟨_,b⟩ := marked_parameter Z U branch t
  rw [a,b]
  apply Subtype.ext
  change c.val ((q (z*r))^1) = c.val ((q (z*1))^r)
  rw [pow_one,q_mul_nat,mul_one]

end AbsoluteHodge.Bridge.Disk.Layers.Front
