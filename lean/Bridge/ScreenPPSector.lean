module
public import Bridge.ScreenPPRoute
public import Bridge.OrbitRealSource

/-! Compute the common sector code from tangential transport. At every level the return code is the reduction of arithmetic transport on the limiting variation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP

variable [Digit] {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}

local notation "p" => Digit.val

set_option maxHeartbeats 620000 in
theorem sector_frame (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
    {x y : W.Mark} {z w : ℂ} (hx : s.C.Good x z) (hy : s.C.Good y w)
    (σ : ℂ →+* ℂ) (hxy : ∀ a, σ (W.loc x a) = W.loc y a)
    (g : GL s.I ℤ_[p]) (up : GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g =
      U.tr x y (W.via σ hxy))
    (n : ℕ) :
    ∃ v : s.reel.T n →+* ℂ, Follows (s.C.setting x z) (s.C.setting y w) σ
      (s.reel.frame n (T.atZ x z)).toRingHom v ∧
      (s.reel.T n).push (ArithmeticSystem.toDigitRing n g) v =
        (s.reel.frame n (T.atZ y w)).toRingHom := by
  obtain ⟨r,hr⟩ := transports_route (s.C.conjugate_setting hxy z w) (T.reports hx) (T.reports hy)
  let u := s.reel.frame n (T.atZ x z)
  have eq : s.h.integral.trZ (T.atZ x z) (T.atZ y w) r = g := by
    apply ArithmeticSystem.Integral.up_injective
    exact (s.h.integral.up_trZ _ _ r).trans ((ht.via x z hx y w hy σ hxy r hr).trans up.symm)
  refine ⟨(EtalePathAction.sol r u).toRingHom,?_,?_⟩
  · exact hr.followsTrSol ((EtalePathAction.read _).symm u)
  · have ch := s.reel.tr_frame n (T.atZ x z) (T.atZ y w) r
    rw [eq] at ch
    exact congrArg Sol.toRingHom ch

def seatAt (T : s.C.TangentialMarking) (x : W.Mark) (z : ℂ) (h : s.C.Good x z) : s.D.P.Y :=
  upLine s.C x (T.atZ x z) (T.base _ _ h)

theorem seatAt_loc (x : W.Mark) (z : ℂ) (h : s.C.Good x z) :
    s.D.P.co (seatAt T x z h) = (x,q z) := Prod.ext rfl (T.w x z h)

theorem seatAt_flag (x : W.Mark) (z : ℂ) (h : s.C.Good x z) :
    s.chart.F (seatAt T x z h) = T.flag s.V x z := rfl

variable {J Z : Type} [Fintype J] [DecidableEq J] (L : J → LineSource W)
    (b : MarkedOrbitBranch W Z) (j : J) (T : (L j).C.TangentialMarking)
local notation "a" => hour (blocks L) (family L) b

lemma starts (z : ℂ) : (a).start j z = (L j).C.setting b.x z := by
  change (L j).C.arc (qbar.val.toRingHom.comp b.coord)
    ((Polynomial.X : Polynomial qbar).map _) z = _
  rw [Polynomial.map_X,Cage.setting,b.loc_x]
  rfl

lemma arrives {i : Z} (u : Pick b.leaf i) (w : ℂ) :
    (a).setting j u.σ w = (L j).C.setting (b.plays u) w := by
  change (L j).C.arc (u.σ.comp b.coord) ((Polynomial.X : Polynomial qbar).map _) w = _
  rw [Polynomial.map_X,Cage.setting]
  have e : u.σ.comp b.coord = (W.loc (b.plays u)).toRingHom := by
    ext x
    exact (b.loc_y u ▸ rfl)
  rw [e]

def sector (n : ℕ) : (a).SectorChart j n where
  z := ((L j).C.exists_good T.cusp b.x).choose
  frame := ((L j).reel.frame n (T.atZ b.x ((L j).C.exists_good T.cusp b.x).choose)).toRingHom
  reports := by
    rw [starts]
    have h := (L j).C.exists_good T.cusp b.x
    have e : ((L j).reel.frame n (T.atZ b.x h.choose)).toRingHom.comp (algebraMap _ _) =
        ((L j).C.W.loc (T.atZ b.x h.choose)).toRingHom :=
      RingHom.ext fun v => Sol.commutes _ v
    exact e.symm ▸ T.reports h.choose_spec

lemma positioned {i : Z} (u : Pick b.leaf i) (s w : ℂ) (h : (L j).C.Good (b.plays u) w) :
    (a).At u j s (q w) (seatAt T _ w h) := by
  refine (seatAt_loc (T := T) _ w h).trans (Prod.ext rfl ?_)
  change q w = (Polynomial.X : Polynomial qbar).eval₂ u.σ (q w)
  rw [Polynomial.eval₂_X]

set_option maxHeartbeats 810000 in
theorem sector_send {U : HodgeSystem Digit.val W (L j).I}
    (ht : T.Reach (L j).V.toArithmeticSystem U.toArithmeticSystem)
    {i : Z} (u : Pick b.leaf i) (s w : ℂ) (h : (L j).C.Good (b.plays u) w)
    (g : GL (L j).I ℤ_[p]) (up : GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g =
      U.tr b.x (b.plays u) (W.via u.aut.toRingHom (b.plays_spec u))) (n : ℕ) :
    (sector L b j T n).Sends u s w (seatAt T _ w h) (ArithmeticSystem.toDigitRing n g) := by
  have hs := (L j).C.exists_good T.cusp b.x
  obtain ⟨v,hv,e⟩ := sector_frame ht hs.choose_spec h u.aut.toRingHom (b.plays_spec u) g up n
  refine ⟨ContinuousMap.const _ (seatAt T _ w h),rfl,fun _ => positioned L b j T u _ _ h,v,?_,e⟩
  unfold Hour.SectorChart.Arrives
  rw [starts,arrives]
  exact hv

end AbsoluteHodge.Bridge.Disk.LineSource
