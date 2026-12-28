module
public import Bridge.K1BettiTrace
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Convergence
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Turn

/-! The frame comparison at the initial node is the prescribed sector
code. Use uniqueness of lifts for the path and uniqueness of the
Puiseux frame at its other end. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux LaurentSeries Metric
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V}

private lemma arrives_unique {j : V.J} {n : ℕ} {b : a.SectorChart j n} {z : ℂ}
    {v w : (V.f j).levels n →+* ℂ}
    (h : b.Arrives p z v) (h' : b.Arrives p z w) : v = w := by
  obtain ⟨e,f,bf,ef,ff⟩ := h
  obtain ⟨d,g,bg,eg,fg⟩ := h'
  have same := (solution_eq_iff (u := b.frame) (v := b.frame) b.reports bf ef bg eg).mp rfl
  have ev : Emits (a.setting j p.σ z) e ((mapHom p.aut.toRingHom).comp f) v := ff
  exact (ev.move ((same_map_iff _).2 same)).unique fg

lemma sends_code {j : V.J} {n : ℕ} {b : a.SectorChart j n} {z s : ℂ}
    {y : (V.f j).P.Y} {g} (h : b.Sends p s z y g) : g = b.code p s z y := by
  have h' : b.Sends p s z y (b.code p s z y) := Classical.epsilon_spec ⟨_,h⟩
  obtain ⟨f,fend,fa,x,hx,push⟩ := h
  obtain ⟨f',fend',fa',x',hx',push'⟩ := h'
  have eq := (V.f j).P.cover.eq_of_comp_eq f.continuous f'.continuous
    (funext fun v => Subtype.ext ((fa v).trans (fa' v).symm)) 1 (fend.trans fend'.symm)
  have xx := arrives_unique hx hx'
  subst x'
  rw [← congrFun eq 0] at push'
  let F := (V.f j).levels n
  let Y : Sol (x.comp (algebraMap (V.f j).C.B F)) F := ⟨x,fun _ => rfl⟩
  apply (F.bijective_pushSol Y).1
  exact Sol.ext fun w => DFunLike.congr_fun (push.trans push'.symm) w

lemma hear_vertex (D : L.Hears t p e) (m : L.LoopData t e) (u : t.Seat) (j : B.B)
    {x x' : Option V.A} (eq : x = x') (hx : t.g.Has (B.key j) x)
    (hx' : t.g.Has (B.key j) x') :
    (D.safe (m.rig.startsAt j _ hx) hx (u.audible e)).hear =
      (D.safe (m.rig.startsAt j _ hx') hx' (u.audible e)).hear := by
  subst x'
  rfl

lemma initial_code (D : L.Hears t p e) (house : House t a)
    (m : L.LoopData t e) (valid : m.Valid) (tuned : a.TunedIn p t.g)
    {u : t.Seat} (c : B.Cast p u) (j : B.B) (k : B.rank j)
    (g : L.G j)
    (shift : (L.F j).push g ((D.performance m.rig (u.audible e)).point j k 0) =
      (L.betti c).point j k 0) :
    L.red j g = L.code p u.s u.z c.y j := by
  have start : (L.F j).push g
      (D.safe (m.rig.start j) (t.g.has_start _) (u.audible e)).hear =
        (a.stop p).fr (B.key j) L.bar (c.y j) := by
    change (L.F j).push g
      (D.safe (m.rig.startsAt j _ (t.g.has_node _ k 0)) (t.g.has_node _ k 0) (u.audible e)).hear =
        (a.stop p).fr (B.key j) L.bar (c.node j k 0) at shift
    rw [hear_vertex D m u j (t.g.node_zero _ _) (t.g.has_node _ k 0) (t.g.has_start _),c.zero] at shift
    exact shift
  have mem (v) : (a.place p (sheet_path u v).s, a.arg p (B.key j) (q u.z)) ∈ (B.f j).P.dom :=
    house.ha.toAdmissibleStage.clearance p _ _ _ (sheet_path u v).ms u.mw
      (mem_ball_self (lt_min (half_pos (norm_pos_iff.mpr (q_ne _))) t.m.size_pos))
  obtain ⟨f,hf,atf,eq⟩ := sheet_trace D house u j k 0 (t.g.node_zero _ _)
    (m.rig.start j) (t.g.has_start _) (fun _ => a.arg p (B.key j) (q u.z))
    continuous_const (fun _ => a.node_zero ..) mem (c.y j) (c.at_start j) g start
  exact sends_code (b := L.grip j) (p := p) (s := u.s) (z := u.z)
    ⟨f,hf,atf,_,valid.aligned p tuned u.z u.2.2 j
      (D.safe (m.rig.start j) (t.g.has_start _) (u.still.audible e)),eq⟩

end AbsoluteHodge.Bridge.K1

