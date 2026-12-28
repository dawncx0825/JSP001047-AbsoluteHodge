module
public import Bridge.K1BettiTarget
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopTrails

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open ShearCalibration Matrix Equiv Filter Arena Schanuel.Circuit
open scoped Alphabet
set_option maxHeartbeats 1900000
attribute [local instance] OriginalSpaceLaws.holds

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {W : WindingLayout b a} {e : ℕ+} {t : Tent V} {i : I} {p : a.Choice i}
    {u : t.Seat} (m : W.LoopData t e) (c : b.Cast p u) (F : ThermalInput) (η : ℝ)

abbrev routeLength (t : Tent V) (w : Sigma b.rank) := t.g.len (b.key w.1) w.2

def routeSong (w : Sigma b.rank) :
    EvaluationDiagram (LoopOperators F η W.X W.Y) (routeLength t w) where
  up h n j := ((W.betti c).song m.kits t.normalize t.C (pageLen F.B n) j (parts F η n j) w).up h
  down h n j := ((W.betti c).song m.kits t.normalize t.C (pageLen F.B n) j (parts F η n j) w).down h
  hit rev := beatPerm F η ((W.betti c).hit w.1 w.2 rev)

theorem betti_tune (rev : Bool) :
    betti_loops m c F η rev = tune (t.g.L.schedule b) (routeSong m c F η) rev := by
  funext n j
  let ev : LoopOperators F η W.X W.Y →* Beat (pageLen F.B n j) (parts F η n j) W.X W.Y :=
    ⟨⟨fun g => g n j,rfl⟩,fun _ _ => rfl⟩
  let s := (W.betti c).song m.kits t.normalize t.C (pageLen F.B n) j (parts F η n j)
  change tune (t.g.L.schedule b) s rev = ev (tune _ _ rev)
  unfold tune
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  change (s w).play rev = ev ((routeSong m c F η w).play rev)
  symm
  apply (routeSong m c F η w).play_induct rev (fun h x => ev x = (s w).part rev h)
  · rw [EvaluationDiagram.part_last]; rfl
  · intro h x ih
    rw [map_mul,map_mul,ih,EvaluationDiagram.part_castSucc]
    rfl

variable {F η} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {L : ℕ} {C δ : ℝ} {x : F.A (W.X × W.Y)}
local notation "front" => Therm.front

def routeBudget (t : Tent V) (b : TestBlocks V) :=
  ∑ w : Sigma b.rank, (2 * routeLength t w + 1)

/-- Independent choices of the two paths are allowed, but the endpoint
shear, order and both matrices along each edge are prescribed. -/
def Excursions (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (η C δ : ℝ) (x : F.A (W.X × W.Y)) (rev : Bool) : Prop :=
  ∀ w : Sigma b.rank, ∃ y z : Fin (routeLength t w + 1) → F.A (W.X × W.Y),
    y 0 = x ∧ z 0 = x ∧
    (∀ h : Fin (routeLength t w), Lane F η front C (δ*η) (y h.castSucc) (y h.succ) ((routeSong m c F η w).up h)) ∧
    (∀ h : Fin (routeLength t w), Lane F η front C (δ*η) (z h.succ) (z h.castSucc) ((routeSong m c F η w).down h)) ∧
    Caps Therm.front.l Therm.front.u (y (Fin.last _)) ∧ Caps Therm.front.l Therm.front.u (z (Fin.last _)) ∧
    dist (run ((W.betti c).hit w.1 w.2 rev) (y (Fin.last _))) (z (Fin.last _)) ≤ C

theorem excursion_trail (rev : Bool) (limit : routeBudget t b ≤ L)
    (h : Excursions m c F η C δ x rev) :
    Trail (Lane F η front C (δ*η)) L x x (betti_loops m c F η rev) := by
  rw [betti_tune]
  refine (Trail.tuneLoop (t.g.L.schedule b) (routeSong m c F η) rev
    (fun w => 2 * routeLength t w + 1) ?_).mono limit
  intro w
  obtain ⟨y,z,hy,hz,up,down,cy,cz,close⟩ := h w
  have hit : Lane F η front C (δ*η) (y (Fin.last _)) (z (Fin.last _))
      ((routeSong m c F η w).hit rev) :=
    .last (σ := (W.betti c).hit w.1 w.2 rev) ⟨cy,cz,W.rack.hit_add false w.1 rev w.2 ((W.betti c).col w.1 w.2),close⟩
  simpa only [hy,hz] using Trail.play (routeSong m c F η w) rev y z up down hit

#print axioms betti_tune
#print axioms excursion_trail
end AbsoluteHodge.Bridge.K1
