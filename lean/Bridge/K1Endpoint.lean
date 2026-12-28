module
public import Bridge.K1JointState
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

abbrev EligibleBand (W : WindingLayout b a) (F : ThermalInput) [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] (E : ArchCharts V) (f : MarkingTests V F.A)
    (d : ∀ j, F.A (W.Tag j)) (D ε : ℝ) : Prop :=
  ∀ j, (E (b.key j)).CalibrationBudget F.k Therm.front (f (b.key j) W.K) (d j) D ε

def atNode (c : b.Cast p u) (w : Sigma b.rank) (n : Fin (routeLength t w + 1)) : b.Y :=
  Function.update c.y w.1 (c.node w.1 w.2 n)

theorem atNode_zero (c : b.Cast p u) (w : Sigma b.rank) : atNode c w 0 = c.y := by
  simp only [atNode,c.zero,Function.update_eq_self]

theorem last_lands (c : b.Cast p u) (j : b.B) (k : b.rank j) :
    c.node j k (Fin.last _) ∈ (b.f j).P.landing := by
  have hb : (b.f j).P.base (c.node j k (Fin.last _)) = a.place p u.s :=
    congrArg Prod.fst (c.at_node j k (Fin.last _))
  change (b.f j).P.z _ = (b.f j).P.aux _
  rw [hb]
  exact (congrArg Prod.snd (c.at_node j k (Fin.last _))).trans (a.node_last ..)

def lastCost (E : ArchCharts V) (c : b.Cast p u) (w : Sigma b.rank) :=
  (E (b.key w.1)).gauge false ((t.g.L.chord (b.key w.1)).name w.2)
    (c.node w.1 w.2 (Fin.last _))

theorem last_hit (budget : EligibleBand W F E f d D ε) (w : Sigma b.rank) (rev : Bool)
    (cost : D * lastCost E c w ≤ C) :
    let y := jointState W F f d (atNode c w (Fin.last _))
    Last Therm.front C y y ((W.betti c).hit w.1 w.2 rev) := by
  have h := ArchChart.last_joint (P:=fun j => (b.f j).P) (I:=b.rank)
    (b:=fun j => (b.f j).brass) (E:=fun j => E (b.key j)) (K:=W.K)
    (f:=fun j => f (b.key j) W.K) (m:=d) (D:=C) budget W.rack
    (atNode c w (Fin.last _)) false w.1 rev w.2 ((t.g.L.chord (b.key w.1)).name w.2)
    (by simp only [atNode,Function.update_self]; exact last_lands c w.1 w.2)
    (by simp only [atNode,Function.update_self]; exact cost)
  simp only [atNode,Function.update_self] at h
  rw [← W.rack.hit_cast (R:=DigitRing W.K.len)] at h
  exact h

#print axioms last_hit
end AbsoluteHodge.Bridge.K1
