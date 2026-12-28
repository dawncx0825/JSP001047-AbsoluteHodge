module
public import Bridge.K1LiftedCast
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


open SurfaceMetric
open scoped UpperHalfPlane
variable {E : ArchCharts V} {D : ℝ}

def NodeEdges (p : a.Choice i) (u : t.Seat) (k C : ℝ) (b : TestBlocks V) : Prop :=
  ∀ (j : b.B) (l : b.rank j) (h : Fin (t.g.len (b.key j) l)),
    Edges ((b.f j).P.U (a.place p u.s))
      (a.node p t.g u.s (MarkedSystems.Puiseux.q u.z) (b.key j) l h.castSucc)
      (a.node p t.g u.s (MarkedSystems.Puiseux.q u.z) (b.key j) l h.succ) C k

theorem steps_of_coordinates (stage : a.AdmissibleStage t.m) (norm : t.normalize = true)
    (valid : m.Valid) (lo : 1 ≤ t.C) (hi : (t.C : ℝ) ≤ C)
    (lift : LiftedCast c) (cost : NodeEdges p u F.k C b)
    (w : Sigma b.rank) (h : Fin (routeLength t w)) :
    writtenEdge W F η C w.1 (c.node w.1 w.2 h.castSucc) (c.node w.1 w.2 h.succ)
      ((routeSong m c F η w).up h) ((routeSong m c F η w).down h) := by
  obtain ⟨z,x,hx⟩ := lift w.1
  have pt (n) : (z.p (x w.2 n)).val =
      a.node p t.g u.s (MarkedSystems.Puiseux.q u.z) (b.key w.1) w.2 n := by
    have eq := z.loft.over (x w.2 n)
    rw [hx] at eq
    exact congrArg Prod.snd (eq.symm.trans (c.at_node w.1 w.2 n))
  have ed : Edges ((b.f w.1).P.U (a.place p u.s))
      (z.p (x w.2 h.castSucc)) (z.p (x w.2 h.succ)) C F.k := by
    rw [pt,pt]
    exact cost w.1 w.2 h
  have he := jet_written (j:=w.1) (z:=z) (F:=F) (η:=η) stage u.ms norm valid lo hi
    (x w.2 h.castSucc) (x w.2 h.succ) ed
  rw [hx,hx] at he
  exact he

theorem betti_coordinates (hear : W.Hears t p e) (house : House t a)
    (hp : a.TunedIn p t.g) (norm : t.normalize = true) (valid : m.Valid)
    (lo : 1 ≤ t.C) (hi : (t.C : ℝ) ≤ C)
    (budget : EligibleBand W F E f d D (δ*η)) (bound : D ≤ C)
    (hit : ∀ c' : b.Cast p u, ∀ w, D * lastCost E c' w ≤ C)
    (hJ : 0 ≤ J)
    (near : dist (debut r.G Therm.front J (W.rack.echo d)) (W.rack.bill r.G Therm.front J) ≤
      ε/5 * √(Real.log F.k))
    (limit : routeBudget t b ≤ L) (cost : NodeEdges p u F.k C b) :
    BettiPaths m c r f L C ε δ J η := by
  obtain ⟨c',hy,lift⟩ := lift_cast c
  have paths : BettiPaths m c' r f L C ε δ J η :=
    betti_of_edges budget bound (hit c') hJ near limit
      (steps_of_coordinates house.ha.toAdmissibleStage norm valid lo hi lift cost)
  unfold BettiPaths at paths
  rw [loops_agree (F:=F) (η:=η) hear house hp valid hy,hy] at paths
  exact paths

#print axioms steps_of_coordinates
#print axioms betti_coordinates
end AbsoluteHodge.Bridge.K1
