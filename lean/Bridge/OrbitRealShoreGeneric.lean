module
public import Bridge.OrbitRealShoreSeed

/-! Arithmetic compatibility can be tested on coefficient conjugations at just one generic mark and a single logarithm on the arc. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

    {V : HodgeSystem p C.W I} {A : HodgeSystem p H I} {R : HodgeSystem p H J}

theorem generic_transport (h : T.Reach V.toArithmeticSystem A.toArithmeticSystem)
    {s : H.Mark} (hs : Function.Injective (H.loc s)) {z : ℂ} (hz : C.Good s z)
    (B : Matrix I J ℚ_[p])
    (test : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (H.loc s a) = H.loc s a)
      (b : C.W.Route (C.W.loc (T.atZ s z)) (C.W.loc (T.atZ s z))),
      Transports (C.setting s z) (C.setting s z) σ.toRingHom b →
      (V.tr (T.atZ s z) (T.atZ s z) b).val * B = B * (R.tr s s (H.via σ.toRingHom k)).val)
    (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (A.tr x y r).val * B = B * (R.tr x y r).val := by
  let u := ((walk s x).trans r).trans (walk y s)
  have eq {K : Type} [Fintype K] [DecidableEq K] (M : ArithmeticSystem p H K) :
      M.tr s s u = M.tr x y r := by
    unfold u
    rw [M.tr_trans _ y,M.tr_trans _ x]
    have w (a b : H.Mark) : M.tr a b (walk a b) = 1 := M.tr_sail ..
    rw [w,w,one_mul,mul_one]
  obtain ⟨σ,k,g⟩ := H.via_full (x := H.loc s) (y := H.loc s) hs hs u
  obtain ⟨b,hb⟩ := PP.transports_route (C.conjugate_setting (σ := σ.toRingHom) k z z)
    (T.reports hz) (T.reports hz)
  rw [← eq A.toArithmeticSystem,← eq R.toArithmeticSystem,← g,
    ← h.via s z hz s z hz σ.toRingHom k b hb]
  exact test σ k b hb

end AbsoluteHodge.Bridge.Disk.Shore
