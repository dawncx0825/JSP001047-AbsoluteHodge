module
public import Bridge.DefectTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-! Polarization on all types in a fixed even degree, with the Tate
shift made explicit in the sign. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing VK
open AbsoluteHodge.Polar
open scoped Common.Analytic ComplexOrder ComplexConjugate

section
variable {V : Type} [TopologicalSpace V] {C : Scene V} (g : Kahler C)
    {p j d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)

private theorem sign_even (p : ℤ) : revSign (p+p) = (-1 : ℂ)^p := by
  have h : ((p+p) * (p+p-1)) / 2 = 2 * (p*p-p) + p := by
    rw [show (p+p)*(p+p-1) = (2 * (p*p-p) + p) * 2 by ring]
    omega
  rw [revSign,h,zpow_add₀ (by simp : (-1:ℂ) ≠ 0),zpow_mul]
  simp

theorem ip_type {a : C.dR} (ha : C.Both (p+j) (p-j) a.val) :
    g.ip a.val a.val = (-1:ℂ)^j * ((-1:ℂ)^p * C.integral (a * g.W (C.dRBar a)).val) := by
  have h : C.dR.Deg (p+p) a := C.dR_deg.mpr (ha.degree.congr (by omega))
  have e : Complex.I ^ (p + j - (p - j)) = (-1:ℂ)^j := by
    rw [show p + j - (p - j) = 2*j by omega,zpow_mul,show Complex.I^(2:ℤ) = -1 by norm_num]
  rw [ip_through,C.tau_both (C.dR_both_iff.mpr ha),e,
    C.rev_deg h,sign_even,map_smul,smul_mul_assoc,mul_smul_comm,
    C.dR_smul_val,C.dR_smul_val,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

variable [CompactSpace V]

theorem weyl_bar (x : C.dR.H) :
    harmonicWeyl g hd (C.dRBar.H x) = C.dRBar.H (harmonicWeyl g hd x) := by
  apply g.rep_injective
  rw [rep_harmonicWeyl,g.rep_bar,g.rep_bar,rep_harmonicWeyl]
  apply C.dR_ext
  funext z
  rw [g.W_apply,C.dRBar_val,C.dRBar_val]
  exact ((g.herm z).bar_W _).symm.trans (congrArg Blade.bar (g.W_apply (g.rep x) z).symm)

theorem weyl_type_pos (t : C.dR.H → ℂ)
    (ht : ∀ a h, t (C.dR.cl a h) = C.integral a.val)
    {u : C.dR.H} (hu : C.dR.H.Deg (2*p) u)
    (hl : u ∈ (C.dRF (p+j)).hIm) (hr : C.dRBar.H u ∈ (C.dRF (p-j)).hIm) (hn : u ≠ 0) :
    0 < (-1:ℂ)^j * ((-1:ℂ)^p * t (C.dRCup.H u (harmonicWeyl g hd (C.dRBar.H u)))) := by
  have E (x y : C.dR.H) :
      t (C.dRCup.H x y) = C.integral (g.rep x * g.rep y).val := by
    have hxy : C.dRCup.H x y = C.dRCup.H (C.dR.cl _ (g.cycle_rep x))
        (C.dR.cl _ (g.cycle_rep y)) := by rw [g.cl_rep,g.cl_rep]
    rw [hxy,C.dRCup.H_cl,ht]
    rfl
  rw [E,rep_harmonicWeyl,g.rep_bar,← ip_type g (g.rep_both (hu.cast (by omega)) hl hr)]
  exact g.ip_pos (g.test_rep _) fun h => hn (g.rep_injective (by rw [map_zero]; exact C.dR_ext h))
end

variable {R : Type} [CommRing R] (X : QP R) (h : X.Proj) {d : ℕ} (hd : X.Dim d)
    (s : R →+* ℂ) [CompactSpace (X.space.pt s)] (g : Kahler (X.scene s))
local notation "C" => X.scene s

omit [CompactSpace (X.space.pt s)] in
theorem smooth_bar (x : X.B s ℂ) :
    (smoothPeriod X s).symm ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) x) = (C).dRBar.H ((smoothPeriod X s).symm x) := by
  apply (C).per_bijective.injective
  rw [Stage.per_dRBar]
  exact ((smoothPeriod X s).apply_symm_apply _).trans
    (congrArg (bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) ((smoothPeriod X s).apply_symm_apply _).symm)

theorem weyl_real (p : ℤ) (x y : X.B s ℂ) :
    weylForm X s p g h hd ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) x) ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) y) = conj (weylForm X s p g h hd x y) := by
  have e : bettiWeyl X s g hd ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) y) = (bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) (bettiWeyl X s g hd y) := by
    let dim : ∀ a, ((C).cdim a : ℤ) = d := fun a => by rw [hd.cdim]
    change (C).per (harmonicWeyl g dim ((smoothPeriod X s).symm ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) y))) =
      (bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) ((C).per (harmonicWeyl g dim ((smoothPeriod X s).symm y)))
    rw [smooth_bar,weyl_bar,Stage.per_dRBar]
    rfl
  change (-1:ℂ)^p * X.pd h s ℂ ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) x) (bettiWeyl X s g hd ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) y)) =
    conj ((-1:ℂ)^p * X.pd h s ℂ x (bettiWeyl X s g hd y))
  rw [e,QP.pd_coeff,map_mul,map_zpow₀,map_neg,map_one]

theorem weyl_signed (p j : ℤ) (x : X.B s ℂ) (hx : (X.B s ℂ).Deg (2*p) x)
    (hf : x ∈ (X.MH s).F (p+j)) (hg : (bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) x ∈ (X.MH s).F (p-j)) (hn : x ≠ 0) :
    0 < (-1:ℂ)^j * weylForm X s p g h hd x ((bCoeff (X.pt s) (starRingEnd ℂ).toAddMonoidHom) x) := by
  let u := (smoothPeriod X s).symm x
  have e : (C).per u = x := (smoothPeriod X s).apply_symm_apply x
  have hF : u ∈ ((C).dRF (p+j)).hIm := by rw [← (X.dRF_tracks s h _).mem,e]; exact hf
  have hG : (C).dRBar.H u ∈ ((C).dRF (p-j)).hIm := by
    rw [← (X.dRF_tracks s h _).mem,Stage.per_dRBar,e]; exact hg
  have dim : ∀ y, ((C).cdim y : ℤ) = d := fun y => by rw [hd.cdim]
  have ht (a) (ha) : X.trace h s ℂ ((C).per ((C).dR.cl a ha)) = (C).integral a.val := by
    rw [QP.trace_eq]
    exact (C).orientation.classic_per (hd.rdim _) ha
  have pos := weyl_type_pos g dim (fun y => X.trace h s ℂ ((C).per y)) ht
    (smoothPeriod_deg X s x hx) hF hG
    ((map_ne_zero_iff _ (smoothPeriod X s).symm.injective).mpr hn)
  change 0 < (-1:ℂ)^j * ((-1:ℂ)^p * X.trace h s ℂ ((C).per
    ((C).dRCup.H u (harmonicWeyl g dim ((C).dRBar.H u))))) at pos
  rw [Stage.per_dRCup,e,← smooth_bar] at pos
  exact pos

end AbsoluteHodge.Bridge.Disk
