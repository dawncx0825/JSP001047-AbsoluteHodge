module
public import Bridge.RationalOpen
public import Bridge.RationalLoop
public import Bridge.ObsMove
public import Geometry.Embedding

/-! Apply the bounded-level CDK argument to the very same vector and
transport the resulting persistence back along a loop of ring points. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence MumfordTate.Spec MumfordTate.Spec.Patch Curves
open Disk ObsGeom
open scoped Common.Analytic

theorem loop_preimage {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {a : A} (γ : PathQ (e a) (e a)) :
    ∃ δ : PathQ a a, δ.push e.continuous = γ := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let δ := (γ.map e.symm.continuous).cast (e.symm_apply_apply a).symm (e.symm_apply_apply a).symm
    exact ⟨PathQ.mk δ,congrArg PathQ.mk (show δ.map e.continuous = γ from
      Path.ext (funext fun t => e.apply_symm_apply (γ t)))⟩

variable {n : ℕ} {f : Parameters n} {Z : QP (Localization.Away f)} (h : Z.Proj)
    {a : domainQ f} {p : ℕ}
local notation "x₀" => principalPoints f a
local notation "d" => (2*(p:ℤ))


def principalMap (f : Parameters n) : C(domainQ f, Localization.Away f →+* ℂ) :=
  ⟨principalPoints f, (principalPoints f).continuous⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
theorem chosen_loop (hx : AlgebraicIndependent ℚ a.val)
    (z : (Z.B x₀ ℚ).slice d) (hz : complexBetti z.val ∈ (Z.MH x₀).F p)
    {I : Type} [Fintype I] [DecidableEq I]
    (e : (Z.B x₀ ℂ).slice d ≃ₗ[ℂ] (I → ℂ))
    (X : Obs a I) (he : X.F = flags h (principalMap f) d (a := a) e p)
    (hr : ∀ j, ∃ q : ℚ, ↑q = e ((bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice d z) j)
    (hi : IsolatedHodge X qbar) (γ : PathQ x₀ x₀) :
    complexBetti (h.woven.motionQ ℚ γ z.val) ∈ (Z.MH x₀).F p := by
  obtain ⟨δ,rfl⟩ := loop_preimage (principalPoints f) γ
  let w := (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice d z
  have hh (q : PathQ a a) : e w ∈ X.F a q 0 ↔
      complexBetti (h.woven.motionQ ℚ (q.push (principalPoints f).continuous) z.val) ∈
        (Z.MH x₀).F p := by
    rw [he,mem_flags,add_zero]
    erw [e.symm_apply_apply w]
    change h.woven.motionQ ℂ (q.push (principalPoints f).continuous)
      (complexBetti z.val) ∈ (Z.MH x₀).F p ↔ _
    rw [show h.woven.motionQ ℂ (q.push (principalPoints f).continuous) (complexBetti z.val) =
      complexBetti (h.woven.motionQ ℚ (q.push (principalPoints f).continuous) z.val) from
      h.woven.universal.motionQ_bCoeff _ _ z.val]
  apply (hh δ).mp
  refine chosen_persistent X qbar constants_dense hi a (hx.extendScalars qbar)
    (.refl a) (e w) hr ((hh _).mpr ?_) a δ
  rw [PathQ.push_refl]
  have hh' : h.woven.motionQ ℚ (.refl x₀) z.val = z.val :=
    DFunLike.congr_fun (h.woven.universal.motionQ_refl ℚ x₀) _
  rwa [hh']

end AbsoluteHodge.Bridge
