module
public import Bridge.ScreenPPWind

/-! Realize the return transport integrally by tangential comparison and account for arbitrary winding when the mark is taken in the unit strip. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP

variable [Digit] {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}

local notation "p" => Digit.val

theorem via_integral (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
    {x y : W.Mark} (σ : ℂ →+* ℂ) (hxy : ∀ a, σ (W.loc x a) = W.loc y a) :
    ∃ g : GL s.I ℤ_[p], GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g =
      U.tr x y (W.via σ hxy) := by
  obtain ⟨z,hx⟩ := s.C.exists_good T.cusp x
  obtain ⟨w,hy⟩ := s.C.exists_good T.cusp y
  obtain ⟨r,hr⟩ := transports_route (s.C.conjugate_setting hxy z w) (T.reports hx) (T.reports hy)
  exact ⟨_,(s.h.integral.up_trZ _ _ r).trans (ht.via x z hx y w hy σ hxy r hr)⟩

variable {Z : Type} {i : Z}
def viaZ (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
    (b : MarkedOrbitBranch W Z) (u : Pick b.leaf i) : GL s.I ℤ_[p] :=
  (via_integral ht u.aut.toRingHom (b.plays_spec u)).choose

lemma viaZ_up (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
    (b : MarkedOrbitBranch W Z) (u : Pick b.leaf i) :
    GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (viaZ ht b u) = U.onAnchor (b.jump u) :=
  (via_integral ht u.aut.toRingHom (b.plays_spec u)).choose_spec.trans
    (ArithmeticSystem.onAnchor_moor _ _ _ _).symm

lemma viaZ_eq (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
    (b : MarkedOrbitBranch W Z) (u : Pick b.leaf i) (h : U.Integral) :
    viaZ ht b u = h.onAnchorZ (b.jump u) :=
  ArithmeticSystem.Integral.up_injective ((viaZ_up ht b u).trans (h.up_onAnchorZ _).symm)

variable {J : Type} [Fintype J] [DecidableEq J] (L : J → LineSource W)
    (b : MarkedOrbitBranch W Z) (j : J) (T : (L j).C.TangentialMarking)
local notation "a" => hour (blocks L) (family L) b

set_option maxHeartbeats 850000 in
theorem strip_send {U : HodgeSystem Digit.val W (L j).I}
    (ht : T.Reach (L j).V.toArithmeticSystem U.toArithmeticSystem)
    (u : Pick b.leaf i) (v w : ℂ) (h : (L j).C.Good (b.plays u) w) :
    let y := seatAt T (b.plays u) (strip w) (shifted h (spin w))
    (a).At u j v (q w) y ∧ ∀ n, (sector L b j T n).Sends u v w y
      (ArithmeticSystem.toDigitRing n (winding T w * viaZ ht b u)) := by
  have hs := (L j).C.exists_good T.cusp b.x
  let y := seatAt T (b.plays u) (strip w) (shifted h (spin w))
  have pos (v : ℂ) : (a).At u j v (q w) y := by
    have e := positioned L b j T u v (strip w) (shifted h (spin w))
    rw [show q (strip w) = q w from q_shift w (spin w)] at e
    exact e
  refine ⟨pos v,?_⟩
  intro n
  obtain ⟨x,hx,e⟩ := sector_frame ht hs.choose_spec h u.aut.toRingHom (b.plays_spec u)
    (viaZ ht b u) (via_integral ht u.aut.toRingHom (b.plays_spec u)).choose_spec n
  refine ⟨ContinuousMap.const _ y,rfl,fun _ => pos _,x,?_,?_⟩
  · unfold Hour.SectorChart.Arrives
    rw [starts,arrives]
    exact hx
  · change ((L j).reel.T n).push (ArithmeticSystem.toDigitRing (I := (L j).I) n (winding T w * viaZ ht b u)) x = _
    rw [map_mul,Torsor.push_mul,e]
    exact spin_frame T h n

end AbsoluteHodge.Bridge.Disk.LineSource
