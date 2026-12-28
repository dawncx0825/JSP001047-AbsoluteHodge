module
public import Bridge.K1Excursions
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FixedScaleAccuracy

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open ShearCalibration Equiv Filter Arena Schanuel.Circuit Schanuel.CAT
open scoped Alphabet
set_option maxHeartbeats 2300000
attribute [local instance] OriginalSpaceLaws.holds Arena.Facts.holds

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {W : WindingLayout b a} {e : ℕ+} {t : Tent V} {i : I} {p : a.Choice i}
    {u : t.Seat} {m : W.LoopData t e} {c : b.Cast p u} {F : ThermalInput}
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] {r : F.SynchronizedShift F.A}
    {J η C δ ε : ℝ} {L : ℕ} {f : MarkingTests V F.A} {d : ∀ j, F.A (W.Tag j)}

def jointState (W : WindingLayout b a) (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (f : MarkingTests V F.A) (d : ∀ j, F.A (W.Tag j)) (y : b.Y) :=
  W.rack.band (W.blockTunes f y) d (F.A.anchor W.C Therm.front.l)

theorem joint_distance (hJ : 0 ≤ J)
    (hx : ∀ j, Caps Therm.front.l Therm.front.u (W.blockTunes f c.y j))
    (hd : ∀ j, Caps Therm.front.l Therm.front.u (d j)) :
    dist (run (lead (W.relabel p u.s u.z c.y)) (debut r.G Therm.front J (jointState W F f d c.y)))
      (W.performance r.G Therm.front J f p u.s u.z c.y ⊠ W.rack.bill r.G Therm.front J) =
    dist (debut r.G Therm.front J (W.rack.echo d)) (W.rack.bill r.G Therm.front J) := by
  have body := W.rack.caps_body hx (caps_anchor F.A le_rfl Therm.front.le)
  have echo := W.rack.caps_echo Therm.front.le hd
  rw [W.performance_eq,ArithmeticLayout.perform_eq W.rack r.G hJ (W.relabel_add p u.s u.z c.y) hx]
  unfold jointState ArithmeticLayout.band
  rw [debut_pack r.G hJ body echo]
  change dist (run (GateSystem.par (R:=Type) (W.relabel p u.s u.z c.y).symm
    (idG : W.Y ⇝ W.Y)) (_ ⊠ _)) _ = _
  rw [run_par,run_id,dist_pack_left]

theorem betti_of_excursions (hJ : 0 ≤ J)
    (hx : ∀ j, Caps Therm.front.l Therm.front.u (W.blockTunes f c.y j))
    (hd : ∀ j, Caps Therm.front.l Therm.front.u (d j))
    (near : dist (debut r.G Therm.front J (W.rack.echo d)) (W.rack.bill r.G Therm.front J) ≤
      ε/5 * √(Real.log F.k))
    (limit : routeBudget t b ≤ L)
    (legs : ∀ rev, Excursions m c F η C δ (jointState W F f d c.y) rev) :
    BettiPaths m c r f L C ε δ J η := by
  refine ⟨jointState W F f d c.y,W.rack.caps_band Therm.front.le hx hd
    (caps_anchor F.A le_rfl Therm.front.le),fun rev => excursion_trail m c rev limit (legs rev),?_⟩
  rw [joint_distance hJ hx hd]
  exact near

#print axioms joint_distance
#print axioms betti_of_excursions
end AbsoluteHodge.Bridge.K1
