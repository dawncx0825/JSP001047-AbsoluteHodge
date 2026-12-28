module
public import Bridge.K1EdgeCriterion
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.OrdinaryPatches
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.RegistryProofs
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


open SurfaceMetric ArithmeticLayout
open scoped UpperHalfPlane
variable {E : ArchCharts V} {D : ℝ}



attribute [local instance] Hoist.holds Keel.holds Hull.holds ArenaPricing.holds Expo.FinitePricing.holds


open Matrix
open scoped UpperHalfPlane
variable {j : b.B} {s : ℂ}
    {z : HyperbolicMarking (b.f j).P (a.place p s)}

lemma frame_reduction (W : WindingLayout b a) (j : b.B) (g : GL (b.rank j) ℤ) :
    W.finger j (W.red j (GeneralLinearGroup.map (Int.castRingHom (DigitRing W.bar)) g)) =
      DigitWindows.ccontra (Word W.K) g := by
  have eq : W.red j (GeneralLinearGroup.map (Int.castRingHom (DigitRing W.bar)) g) =
      GeneralLinearGroup.map (Int.castRingHom (DigitRing W.K.len)) g := by
    apply Units.ext
    ext x y
    change DigitRing.low W.le_bar (↑(g.val x y)) = ↑(g.val x y)
    rw [map_intCast]
  rw [eq]
  exact DigitWindows.ccontra_map (Int.castRingHom (DigitRing W.K.len))
    (fun i x => Int.cast_smul_eq_zsmul (DigitRing W.K.len) i x) g

def jetLegs (m : W.LoopData t e) (p : a.Choice i) (F : ThermalInput) (η : ℝ)
    (j : b.B) (x y : (b.f j).P.Y) : LoopOperators F η W.X W.Y :=
  fun n l => Jet.run a p (b.key j) W.bar (m.kits j) (W.rep (pageLen F.B n) l j)
    x y t.normalize (parts F η n l) (t.C * parts F η n l)

theorem jet_leg (wh : Jet.Wharf a p (b.key j) W.bar z (m.kits j))
    (lo : 1 ≤ t.C) (hi : (t.C : ℝ) ≤ C) (x y : ℍ) :
    Leg F η z.p ((W.rack.jointAt j).comp
      ((DigitWindows.ccontra (Word W.K)).comp (z.mon (b.f j).brass)))
      x y C (jetLegs m p F η j (z.loft.mark x) (z.loft.mark y)) := by
  let τ := (W.rack.jointAt j).comp ((W.finger j).comp ((W.red j).comp wh.e.ι))
  refine ⟨wh.r,τ,?_,fun n => ⟨t.C,lo,hi,wh.badge,t.normalize,_,_,
    tendsto_const_nhds,tendsto_const_nhds,.of_forall fun l => ?_⟩⟩
  · intro γ
    dsimp only [τ,MonoidHom.comp_apply]
    rw [wh.twist,frame_reduction]
  · obtain ⟨A,B,cover,read⟩ := wh.recipe (W.rep (pageLen F.B n) l j)
    exact ⟨_,_,_,A,B,cover,read x y _ _ _⟩

theorem jet_written (stage : a.AdmissibleStage t.m) (hs : ‖s‖ < t.m.size)
    (norm : t.normalize = true) (valid : m.Valid) (lo : 1 ≤ t.C) (hi : (t.C : ℝ) ≤ C)
    (x y : ℍ) (ed : Edges ((b.f j).P.U (a.place p s)) (z.p x) (z.p y) C F.k) :
    writtenEdge W F η C j (z.loft.mark x) (z.loft.mark y)
      (jetLegs m p F η j (z.loft.mark x) (z.loft.mark y))
      (jetLegs m p F η j (z.loft.mark y) (z.loft.mark x)) := by
  have wh : Jet.Wharves := Jet.Wharves.of_prerequisites Jet.StageLines.of_prerequisites Jet.Anchorage.holds
  obtain ⟨d⟩ := wh stage p (b.key j) W.bar hs (v:=t.normalize) (by simp [norm]) z (valid.ready j)
  exact ⟨_,z,x,y,rfl,rfl,ed,jet_leg d lo hi x y,jet_leg d lo hi y x⟩

#print axioms jet_leg
#print axioms jet_written
end AbsoluteHodge.Bridge.K1
