module
public import Bridge.ObsHorizontal
public import Bridge.ObsDisk

/-! A local branch on a convex chart of a principal open is horizontal
for the genuine geometric filtration. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1000000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo
open OAI.NumberTheory.Transcendence MumfordTate.Spec Curves
open Filter Topology Metric AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Pairing ι}

theorem pure_reverse {F : Filtration ι} (h : B.Pure F) : PurePol B.Q F := by
  refine ⟨B.herm,h.anti,⟨_,h.top⟩,⟨_,h.bot⟩,?_,?_,?_⟩
  · intro p x
    have m := eq_top_iff.mp (h.compl p).sup_eq_top (Submodule.mem_top (x := x))
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp m
    refine ⟨a,ha,?_⟩
    rw [← eq_sub_of_add_eq' e]
    exact hb
  · intro p x y hx hy
    exact h.iso (1-p) _ _ hx (by rwa [sub_sub_cancel])
  · intro p x hx hy hn
    have a := h.pos p x hn hx hy
    have he (u v : ι → ℂ) : star (star u ⬝ᵥ B.Q *ᵥ v) = star v ⬝ᵥ B.Q *ᵥ u := by
      rw [Matrix.star_dotProduct,star_star,Matrix.star_mulVec,B.herm.eq,Matrix.dotProduct_mulVec]
    have im := congrArg Complex.im (he x x)
    rw [Complex.star_def,Complex.conj_im] at im
    rw [show (-1 : ℂ)^p = ((-1 : ℝ)^p : ℝ) by push_cast; rfl,
      Complex.pos_iff,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    exact ⟨a,by rw [show (star x ⬝ᵥ B.Q *ᵥ x).im = 0 by linarith,mul_zero]⟩

variable {r : ℕ} (f : Parameters r) {Y : QP (Localization.Away f)} (h : Y.Proj)
    {a : domainQ f} (n p : ℤ)
    (e : (Y.B (points f a) ℂ).slice n ≃ₗ[ℂ] (ι → ℂ))
    (hp : ∀ x γ, B.Pure (flags h (points f) n e p x γ))

include hp in
theorem horizontal_flags :
    Branchwise (flags h (points f) n e p) MumfordTate.H.VHS.Horizontal := by
  classical
  intro x γ
  have ho : IsOpen (domainQ f) :=
    isOpen_ne_fun (f.map (algebraMap ℚ ℂ)).continuous_eval continuous_const
  obtain ⟨ρ,hρ,hU⟩ := Metric.isOpen_iff.mp ho x.val x.property
  let U := ball x.val ρ
  have hx : x.val ∈ U := mem_ball_self hρ
  let x' : U := ⟨x,hx⟩
  let u : U → domainQ f := Set.inclusion hU
  have hu : Continuous u := continuous_inclusion hU
  let := (convex_ball x.val ρ).contractibleSpace ⟨x,hx⟩
  let β (t : U) : πpath a (u t) := γ.trans ((PathQ.some x' t).push hu)
  let G (t : U) := flags h (points f) n e p (u t) (β t)
  let H (t : Fin r → ℂ) := if ht : t ∈ U then G ⟨t,ht⟩ else G x'
  have eq (t : U) : H t.val = G t := dite_eq_left t.property
  have bh (t : U) : B.Pure (H t.val) := by rw [eq]; exact hp _ _
  have hh : lines B H U := by
    intro D hD z v hm
    let b (t : D) : U := ⟨z + t.val • v,hm t⟩
    have hb : Continuous b := Continuous.subtype_mk (by fun_prop) _
    have hbu : Continuous (u ∘ b) := hu.comp hb
    have path (t w : D) (q : πpath t w) :
        β (b w) = (β (b t)).trans (q.push hbu) := by
      unfold β
      rw [Path.Homotopic.Quotient.trans_assoc,PathQ.push_comp _ hb hu,← PathQ.push_trans,
        Subsingleton.elim ((PathQ.some x' (b t)).trans _) (PathQ.some x' (b w))]
    have eg : (fun t : D => H (z + t.val • v)) = fun t => G (b t) := funext fun t => eq (b t)
    rw [eg]
    exact disk_varies h (points f) n e _ hbu (fun t => β (b t)) path p (fun x q => pure_reverse (hp x q))
      (horizontal_line f h hD _ hbu z v (fun _ => rfl))
  refine ⟨H,Subtype.val ⁻¹' U,(continuous_subtype_val.tendsto x) (ball_mem_nhds _ hρ),
    lines_horizontal hh isOpen_ball (fun t ht => bh ⟨t,ht⟩) x.val hx,?_⟩
  intro y q hq
  let y' : U := ⟨y,by simpa using (show (q 1).val ∈ U from hq ⟨1,rfl⟩)⟩
  let q' : Path x' y' :=
    { toFun := fun t => ⟨q t,hq ⟨t,rfl⟩⟩
      continuous_toFun := continuous_subtype_val.comp q.continuous |>.subtype_mk _
      source' := Subtype.ext (congrArg (fun u : domainQ f => u.val) q.source)
      target' := Subtype.ext (congrArg (fun u : domainQ f => u.val) q.target) }
  refine Eq.trans ?_ (eq y').symm
  unfold G β
  rw [Subsingleton.elim (PathQ.some x' y') (PathQ.mk q')]
  rfl

end AbsoluteHodge.Bridge.ObsGeom
