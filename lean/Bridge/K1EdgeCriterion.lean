module
public import Bridge.K1WrittenEdges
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



attribute [local instance] Keel.holds Hull.holds ArenaPricing.holds Expo.FinitePricing.holds

def routeCeiling (t : Tent V) := Finset.univ.sup (fun j => routeBudget t (V.oneBlock j))

theorem route_le (t : Tent V) (j : V.J) :
    routeBudget t (V.oneBlock j) ≤ routeCeiling t :=
  Finset.le_sup (f := fun j => routeBudget t (V.oneBlock j)) (Finset.mem_univ j)

theorem all_last_costs {N : ℕ} (plays : ∀ j, (E j).Plays N) (t : Tent V) (hD : 0 ≤ D) :
    ∀ᶠ C : ℝ in atTop, D ≤ C ∧
      ∀ {I : Type} {a : Hour V I} {b : TestBlocks V} {i : I} {p : a.Choice i}
        {u : t.Seat} (c : b.Cast p u), a.AdmissibleStage t.m →
        ∀ w, D * lastCost E c w ≤ C := by
  obtain ⟨H,bounds⟩ := (eventually_all.mpr fun j => eventually_all.mpr fun k =>
    (plays j).gauge_le t.m.compact false ((t.g.L.chord j).name k)).exists
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (D * H)] with C hd hc
  refine ⟨hd,?_⟩
  intro I a b i p u c stage w
  refine le_trans (mul_le_mul_of_nonneg_left (bounds (b.key w.1) w.2 _
    (last_lands c w.1 w.2) ?_) hD) hc
  have hb : (b.f w.1).P.base (c.node w.1 w.2 (Fin.last _)) = a.place p u.s :=
    congrArg Prod.fst (c.at_node w.1 w.2 (Fin.last _))
  exact hb.symm ▸ stage.lands p u.s u.ms

theorem betti_of_edges (budget : EligibleBand W F E f d D (δ*η))
    (bound : D ≤ C) (cost : ∀ w, D * lastCost E c w ≤ C)
    (hJ : 0 ≤ J)
    (near : dist (debut r.G Therm.front J (W.rack.echo d)) (W.rack.bill r.G Therm.front J) ≤
      ε/5 * √(Real.log F.k))
    (limit : routeBudget t b ≤ L)
    (edges : ∀ w (h : Fin (routeLength t w)), writtenEdge W F η C w.1
      (c.node w.1 w.2 h.castSucc) (c.node w.1 w.2 h.succ)
      ((routeSong m c F η w).up h) ((routeSong m c F η w).down h)) :
    BettiPaths m c r f L C ε δ J η := by
  have depth : CoverDepthLaw := coverDepthLaw_holds
  exact betti_of_excursions hJ (fun j => (budget j).caps _) (fun j => (budget j).mark)
    near limit (calibrated_excursion budget bound cost edges)

#print axioms route_le
#print axioms all_last_costs
#print axioms betti_of_edges
end AbsoluteHodge.Bridge.K1
