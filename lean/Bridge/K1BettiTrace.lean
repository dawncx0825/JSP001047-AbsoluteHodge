module
public import Bridge.K1BettiFiber

/-! Continue each vertex in the sheet variable. The pulled-back
finite frame is constant relative to the chosen Betti lift. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V}

def sheet_path (u : t.Seat) (v : unitInterval) : t.Seat :=
  ⟨((v:ℝ) • u.s,u.z),pod_slide u.2 v⟩

@[simp] lemma slide_zero (u : t.Seat) : sheet_path u 0 = u.still := by
  apply Subtype.ext
  simp [sheet_path,Tent.Seat.still]

@[simp] lemma slide_one (u : t.Seat) : sheet_path u 1 = u := by
  apply Subtype.ext
  simp [sheet_path,Tent.Seat.s,Tent.Seat.z]

lemma slide_cont (u : t.Seat) : Continuous fun v : unitInterval => (sheet_path u v).s :=
  continuous_subtype_val.smul continuous_const

lemma sheet_trace (D : L.Hears t p e) (house : House t a)
    (u : t.Seat) (j : B.B) (k : B.rank j) (n : t.g.Node (B.key j) k)
    {x : Option V.A} (node : t.g.node (B.key j) k n = x)
    (r : L.InitialConstraint e j x) (hx : t.g.Has (B.key j) x)
    (z : unitInterval → ℂ) (cz : Continuous z)
    (hz : ∀ v, a.node p t.g (sheet_path u v).s (q u.z) (B.key j) k n = z v)
    (mem : ∀ v, (a.place p (sheet_path u v).s,z v) ∈ (B.f j).P.dom)
    (y : (B.f j).P.Y) (hy : (B.f j).P.co y = (a.place p u.s,z 1))
    (g : L.G j) (shift : (L.F j).push g (D.safe r hx (u.audible e)).hear =
      (a.stop p).fr (B.key j) L.bar y) :
    ∃ f : C(unitInterval, (B.f j).P.Y), f 1 = y ∧
      (∀ v, (B.f j).P.co (f v) = (a.place p (sheet_path u v).s,z v)) ∧
      ((B.f j).levels L.K.len).push (L.red j g)
        ((D.safe r hx (u.still.audible e)).hear.comp (L.drop j).ψ) =
          (a.stop p).fr (B.key j) L.K.len (f 0) := by
  obtain ⟨loc,U,h⟩ := house.ha.holds p
  have hc : Continuous (fun v => a.place p (sheet_path u v).s) :=
    (house.ha.cont p).comp_continuous (slide_cont u)
      (fun v => mem_ball_zero_iff.mpr (sheet_path u v).ms)
  let F : C(unitInterval,(B.f j).P.dom) := ⟨fun v => ⟨_,mem v⟩,(hc.prodMk cz).subtype_mk _⟩
  have init : (B.f j).P.loc y = F 1 := Subtype.ext (by
    change (B.f j).P.co y = (a.place p (sheet_path u 1).s,z 1)
    rw [slide_one,hy])
  let : LocallyPathConnectedSpace unitInterval := Convex.locallyPathConnectedSpace ℝ (convex_Icc ..)
  obtain ⟨f,hf,proj⟩ := ((B.f j).P.cover.existsUnique_continuousMap_lifts F 1 y init).exists
  have at_f (v) : (B.f j).P.co (f v) = (a.place p (sheet_path u v).s,z v) :=
    congrArg Subtype.val (congrFun proj v)
  have land (v) : (B.f j).P.base (f v) ∈ U := by
    have hb : (B.f j).P.base (f v) = a.place p (sheet_path u v).s := congrArg Prod.fst (at_f v)
    rw [hb]
    exact h.lands _ (sheet_path u v).ms
  refine ⟨f,hf,at_f,?_⟩
  let Y := fun v => (D.safe r hx ((sheet_path u v).audible e)).hear
  let Z := fun v => (a.stop p).fr (B.key j) L.bar (f v)
  have cy (w) : Continuous (fun v => Y v w) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (D.cont r hx ((sheet_path u v).audible e) w).comp (f := fun b => ((sheet_path u b).s,u.root e))
      (((slide_cont u).prodMk (continuous_const (y := u.root e))).continuousAt)
  have cz' (w) : Continuous (fun v => Z v w) :=
    ((h.shown (B.key j)).cont L.bar w).comp_continuous f.continuous land
  have same (v) : (Y v).comp (algebraMap (B.f j).C.B (L.F j)) =
      (Z v).comp (algebraMap (B.f j).C.B (L.F j)) := by
    have mark := mark_lies (t := t) h.toTrack (sheet_path u v).ms (j := B.key j) (at_f v) L.bar
    have tune := track_tuning (t := t) house.ha.toAdmissibleStage h.toTrack (sheet_path u v).ms
    have safe := D.safe r hx ((sheet_path u v).audible e)
    apply (B.f j).C.hom_ext
    · exact fun x => (safe.hear_base tune x).trans (mark.base x).symm
    · refine (safe.hear_line tune).trans (Eq.trans ?_ mark.val.symm)
      rw [Tent.Seat.eq, ← hz,h.node house.ha.toAdmissibleStage _ (sheet_path u v).ms,node]
      cases x <;> simp [Hour.path,Hour.arg,sheet_path,Tent.Seat.z]
  have at1 : (L.F j).push g (Y 1) = Z 1 := by
    unfold Y Z
    rw [slide_one,hf]
    exact shift
  have at0 := push_constant (L.F j) Y Z cy cz' same at1 0
  unfold Y Z at at0
  rw [slide_zero] at at0
  refine ((L.drop j).push_comp g (D.safe r hx (u.still.audible e)).hear).symm.trans ?_
  rw [at0]
  exact (h.shown (B.key j)).lower L.le_bar (f 0) (land 0)

end AbsoluteHodge.Bridge.K1

