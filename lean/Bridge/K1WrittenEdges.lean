module
public import Bridge.K1Endpoint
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


variable [CoverDepthLaw] [Expo.FinitePricing] [ArenaPricing] [F.A.Spry]

def writtenEdge (W : WindingLayout b a) (F : ThermalInput) (η C : ℝ) (j : b.B)
    (x y : (b.f j).P.Y) (A B : LoopOperators F η W.X W.Y) : Prop :=
  ∃ (v : V.T) (s : HyperbolicMarking (b.f j).P v) (a₀ a₁ : ℍ),
    s.loft.mark a₀ = x ∧ s.loft.mark a₁ = y ∧
    Edges ((b.f j).P.U v) (s.p a₀) (s.p a₁) C F.k ∧
    let ρ := (W.rack.jointAt j).comp
      ((DigitWindows.ccontra (Word W.K)).comp (s.mon (b.f j).brass))
    Leg F η s.p ρ a₀ a₁ C A ∧ Leg F η s.p ρ a₁ a₀ C B

theorem lane_pair (budget : EligibleBand W F E f d D (δ*η)) (bound : D ≤ C)
    {j : b.B} {x y : (b.f j).P.Y} {A B : LoopOperators F η W.X W.Y}
    (h : writtenEdge W F η C j x y A B) (z : b.Y) :
    let X := jointState W F f d (Function.update z j x)
    let Y := jointState W F f d (Function.update z j y)
    Lane F η Therm.front C (δ*η) X Y A ∧ Lane F η Therm.front C (δ*η) Y X B := by
  obtain ⟨v,s,a₀,a₁,rfl,rfl,ed,fw,bw⟩ := h
  have oval := ArchChart.oval_joint (P:=fun j => (b.f j).P) (I:=b.rank)
    (b:=fun j => (b.f j).brass) (E:=fun j => E (b.key j)) (K:=W.K)
    (f:=fun j => f (b.key j) W.K) (m:=d) budget W.rack z j (b.f j).punctured s
  have o := oval.mono F.k_one bound le_rfl
  have back : Edges ((b.f j).P.U v) (s.p a₁) (s.p a₀) C F.k :=
    ⟨ed.right,ed.left,ed.ball_right,ed.ball_left,by rw [dist_comm]; exact ed.sep⟩
  exact ⟨.step o ed fw, .step o back bw⟩

theorem calibrated_excursion (budget : EligibleBand W F E f d D (δ*η)) (bound : D ≤ C)
    (cost : ∀ w, D * lastCost E c w ≤ C)
    (edges : ∀ w (h : Fin (routeLength t w)), writtenEdge W F η C w.1
      (c.node w.1 w.2 h.castSucc) (c.node w.1 w.2 h.succ)
      ((routeSong m c F η w).up h) ((routeSong m c F η w).down h)) (rev : Bool) :
    Excursions m c F η C δ (jointState W F f d c.y) rev := by
  intro w
  let path := fun n => jointState W F f d (atNode c w n)
  have h : path 0 = jointState W F f d c.y := by unfold path; rw [atNode_zero]
  have last := last_hit budget w rev (cost w)
  exact ⟨path,path,h,h,fun h => (lane_pair budget bound (edges w h) c.y).1,
    fun h => (lane_pair budget bound (edges w h) c.y).2,last.capsX,last.capsY,last.dist_le⟩

#print axioms lane_pair
#print axioms calibrated_excursion
end AbsoluteHodge.Bridge.K1
