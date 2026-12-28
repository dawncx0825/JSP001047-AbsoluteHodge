module
public import Bridge.SeedParameterRel
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! Divide the actual pencil by a local frame. On its zero set the constant
term is time times a locally bounded analytic coefficient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence LineBundle
set_option maxHeartbeats 1550000

variable {R : Type} [CommRing R] (Y : SchFT R)
  {L : Y.X.Line} {b g h : Y.X.Raw} {u : (family Y).X.Raw}

theorem split_equation (hb : L.Reg b) (hg : L.Reg g) (hh : L.Reg h)
    (hu : ((projY Y).lineMap L).Reg u) :
    ∃ a : (family Y).X.Raw, ((projY Y).lineMap L).Reg a ∧
      equation Y b g h u = (projY Y).rawMap b + time Y * a := by
  have ht (z) : (family Y).X.RegAt z (time Y) := Scheme.Hom.regAt_spCoord ..
  have hd : ((projY Y).lineMap L).Reg ((time Y - (1 : (family Y).X.Raw)) * u) :=
    fun z => (hu z).left_mul' (((family Y).X.regAtSubring z).sub_mem (ht z)
      ((family Y).X.regAtSubring z).one_mem)
  have hv := (((hh.sub hb).sub hg).pull (projY Y)).add hd
  refine ⟨_,(hg.pull (projY Y)).add (hv.left_mul' ht),?_⟩
  rw [equation,arc,sq,mul_add (time Y),← add_assoc,← mul_assoc]

theorem frame_estimate (hb : L.Reg b) (hg : L.Reg g) (hh : L.Reg h)
    (hu : ((projY Y).lineMap L).Reg u) (z : (family Y).X.pt ℂ) :
    ∃ (v : Y.X.Rawˣ) (C : ℝ), 0 < C ∧ Y.X.RegAt ((projY Y).pt z).support (v.val * b) ∧
      ∀ᶠ w in 𝓝 z, w.eval (equation Y b g h u) = 0 →
        ‖((projY Y).pt w).eval (v.val * b)‖ ≤ ‖w.eval (time Y)‖ * C := by
  obtain ⟨a,ha,e⟩ := split_equation Y hb hg hh hu
  let p := projY Y
  obtain ⟨v,hv⟩ := L.exists_frame' (p z.support)
  have regular : Y.X.RegAt (p.pt z).support ((v⁻¹).val * b) := by
    rw [Scheme.pt.support_pt]
    exact hv.frame_iff'.mp (hb _)
  let r := p.rawMap ((v⁻¹).val) * a
  have hr : (family Y).X.RegAt z.support r := by
    let t := Units.map p.rawMap.toMonoidHom v
    have ht : (p.lineMap L).RegAt z.support t.val := hv.pull p z.support
    have eq : p.rawMap ((v⁻¹).val) = (t⁻¹).val := rfl
    rw [show r = (t⁻¹).val * a by rw [← eq]]
    exact ht.frame_iff'.mp (ha _)
  let C := ‖z.eval r‖ + 1
  refine ⟨v⁻¹,C,by unfold C; positivity,regular,?_⟩
  have cont : ContinuousAt (fun w => ‖w.eval r‖) z := (Scheme.pt.continuousAt_eval hr).norm
  filter_upwards [cont.eventually (gt_mem_nhds (show ‖z.eval r‖ < C by unfold C; linarith))]
    with w hw hzero
  have eq : ((projY Y).pt w).eval ((v⁻¹).val * b) + w.eval (time Y) * w.eval r = 0 := by
    have h₀ := congrArg (fun c => w.eval (p.rawMap ((v⁻¹).val)) * c) hzero
    rw [e,map_add,map_mul] at h₀
    rw [Scheme.pt.eval_pt,map_mul,map_mul,show r = p.rawMap ((v⁻¹).val) * a from rfl,map_mul]
    rw [mul_add,mul_left_comm _ (w.eval (time Y)),mul_zero] at h₀
    exact h₀
  rw [eq_neg_of_add_eq_zero_left eq,norm_neg,norm_mul]
  exact mul_le_mul_of_nonneg_left (le_of_lt hw) (norm_nonneg _)

#print axioms split_equation
#print axioms frame_estimate
end AbsoluteHodge.Bridge.Affine.Pencil.Off
