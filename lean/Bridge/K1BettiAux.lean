module
public import Bridge.K1BettiStart
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock

/-! At the far endpoint the generator is locally constant. Evaluate it
where the sheet variable vanishes and use the written arithmetic column. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric Filter Matrix
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V}

lemma final_column (D : L.Hears t p e) (house : House t a)
    (m : L.LoopData t e) (valid : m.Valid)
    {u : t.Seat} (c : B.Cast p u) (j : B.B) (k : B.rank j)
    (g : L.G j)
    (shift : (L.F j).push g ((D.performance m.rig (u.audible e)).point j k (Fin.last _)) =
      (L.betti c).point j k (Fin.last _)) :
    (L.betti c).col j k = (L.red j g).val *ᵥ m.rig.col j k := by
  have endpt : t.g.Has (B.key j) (some (B.f j).C.aux) := by
    simpa only [RouteSelection.node_last] using t.g.has_node (B.key j) k (Fin.last _)
  let r := m.rig.startsAt j _ endpt
  let y := c.node j k (Fin.last _)
  have last : (L.F j).push g (D.safe r endpt (u.audible e)).hear =
      (a.stop p).fr (B.key j) L.bar y := by
    change (L.F j).push g
      (D.safe (m.rig.startsAt j _ (t.g.has_node _ k (Fin.last _)))
        (t.g.has_node _ k (Fin.last _)) (u.audible e)).hear =
        (a.stop p).fr (B.key j) L.bar y at shift
    rw [hear_vertex D m u j (t.g.node_last _ _) (t.g.has_node _ k (Fin.last _)) endpt] at shift
    exact shift
  let base := fun v => a.place p (sheet_path u v).s
  have cb : Continuous base :=
    (house.ha.cont p).comp_continuous (slide_cont u)
      (fun v => mem_ball_zero_iff.mpr (sheet_path u v).ms)
  let P := (B.f j).P
  have hy : P.co y = (a.place p u.s,P.aux (base 1)) := by
    unfold base
    rw [slide_one]
    simpa only [Hour.node_last] using c.at_node j k (Fin.last _)
  obtain ⟨f,hf,atf,eq⟩ := sheet_trace D house u j k (Fin.last _) (t.g.node_last _ _)
    r endpt (fun v => P.aux (base v)) (P.aux_cont.comp cb) (fun _ => a.node_last ..)
    (fun _ => P.aux_mem _) y hy g last
  have landing (v) : f v ∈ P.landing := by
    change P.z (f v) = P.aux (P.base (f v))
    rw [MarkedLines.z,MarkedLines.base,atf]
  have at0 : P.base (f 0) = (a.stop p).t := by
    rw [MarkedLines.base, atf, slide_zero]
    exact house.ha.zero p
  obtain ⟨w,lies,co,v,sound,cols⟩ := valid.writes j endpt
  have aux : (D.safe r endpt (u.still.audible e)).hear.comp (L.drop j).ψ = p.σ.comp w := by
    apply RingHom.ext
    intro t'
    rw [RingHom.comp_apply, Reed.Safe.hear_apply, RingHom.comp_apply, ← co]
    exact (r.mute_edge rfl _).eval_zero
  rw [aux] at eq
  let name := (t.g.L.chord (B.key j)).name k
  have const : IsLocallyConstant (fun v => (B.f j).brass.gen.note name (f v)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro v
    filter_upwards [f.continuous.continuousAt.eventually
      ((B.f j).brass.gen.local_note name _ (landing v))] with w hw
    exact hw (landing w)
  have hn := const.apply_eq_of_preconnectedSpace 0 1
  rw [hf] at hn
  have hm := sound p _ _ lies (L.red j g) (f 0) at0 (landing 0) eq name
  rw [cols k]
  rw [hn] at hm
  exact hm.symm

end AbsoluteHodge.Bridge.K1

