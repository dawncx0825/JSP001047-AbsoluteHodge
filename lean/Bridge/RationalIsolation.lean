module
public import Bridge.RationalChosen

/-! The only isolated points to check are rational Betti vectors at the
ends of local paths with specified algebraic coordinates held fixed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence MumfordTate.Spec MumfordTate.Spec.Patch Curves
open Disk ObsGeom Filter Topology
open scoped Common.Analytic
variable {n : ℕ} {f : Parameters n} {Z : QP (Localization.Away f)} (h : Z.Proj)
    {a x y : domainQ f} {p : ℕ}
set_option maxHeartbeats 1100000

def rationalRide (γ : PathQ x y) (v : (Z.B (principalMap f x) ℚ).slice (2*(p:ℤ))) :
    (Z.B (principalMap f y) ℚ).slice (2*(p:ℤ)) :=
  (h.woven.motionQ ℚ (γ.push (principalMap f).continuous)).slice (2*(p:ℤ)) v

def scalarBetti {R : Type} [CommRing R] {T : QP R} {s : R →+* ℂ} {m : ℤ}
    (v : (T.B s ℚ).slice m) : (T.B s ℂ).slice m :=
  (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice m v

theorem ride_scalar (γ : PathQ x y) (v : (Z.B (principalMap f x) ℚ).slice (2*(p:ℤ))) :
    ObsGeom.move h (principalMap f) (2*(p:ℤ)) γ (scalarBetti (T := Z) v) =
      scalarBetti (T := Z) (rationalRide h (p := p) γ v) :=
  Subtype.ext (h.woven.universal.motionQ_bCoeff _ _ v.val)

def SliceIsolation : Prop :=
  ∀ (x : domainQ f) (p : ℕ) (v : (Z.B (principalMap f x) ℚ).slice (2*(p:ℤ))),
    complexBetti v.val ∈ (Z.MH (principalMap f x)).F p →
    ∀ I : Finset (Fin n), (∀ i ∈ I, x.val i ∈ Set.range (algebraMap qbar ℂ)) →
    ∀ U ∈ 𝓝 x, (∀ (y : domainQ f) (γ : Path x y), (∀ t, γ t ∈ U) →
        (∀ i ∈ I, y.val i = x.val i) →
        complexBetti (rationalRide h (p := p) (PathQ.mk γ) v).val ∈
          (Z.MH (principalMap f y)).F p → y = x) →
    ∀ i, x.val i ∈ Set.range (algebraMap qbar ℂ)

variable {I : Type} [Fintype I] [DecidableEq I]
    (e : (Z.B (principalMap f a) ℂ).slice (2*(p:ℤ)) ≃ₗ[ℂ] (I → ℂ))
    (X : Obs a I) (he : X.F = flags h (principalMap f) (2*(p:ℤ)) (a := a) e p)

include he in
theorem flags_ride (γ : PathQ a x) (v : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ))) :
    e (scalarBetti (T := Z) v) ∈ X.F x γ 0 ↔
    complexBetti (rationalRide h (p := p) γ v).val ∈ (Z.MH (principalMap f x)).F p := by
  rw [he,mem_flags,LinearEquiv.symm_apply_apply,add_zero,ride_scalar]
  rfl

include he in
theorem isolated_of_rational (hi : SliceIsolation h)
    (int : ∀ v : I → ℂ, (∀ i, ∃ m : ℤ, (m:ℂ) = v i) →
        ∃ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)), e (scalarBetti (T := Z) w) = v) :
    IsolatedHodge X qbar := by
  intro x γ v hv hF F hc J hJ hai
  obtain ⟨w,rfl⟩ := int v hv
  obtain ⟨U,hU,hu⟩ := hc
  apply hi x p (rationalRide h (p := p) γ w) ((flags_ride h e X he γ w).mp hF) J hJ
    (U ∩ {y : domainQ f | y.val ∈ sliceAt {z | e (scalarBetti (T := Z) w) ∈ F z 0} J x.val →
        y.val = x.val}) (inter_mem hU (continuous_subtype_val.continuousAt hai))
  intro y δ hd hfix hh
  have hδ := hd 1
  rw [δ.target] at hδ
  apply Subtype.ext
  apply hδ.2
  refine ⟨?_,hfix⟩
  change e (scalarBetti (T := Z) w) ∈ F y.val 0
  have hxy : X.F y (γ.trans (PathQ.mk δ)) = F y.val := hu δ (fun t => (hd t).1)
  rw [← hxy]
  apply (flags_ride h e X he _ w).mpr
  change complexBetti (h.woven.motionQ ℚ
    ((γ.trans (PathQ.mk δ)).push (principalMap f).continuous) w.val) ∈ _
  rw [PathQ.push_trans]
  have ht := h.woven.universal.motionQ_trans ℚ (γ.push (principalMap f).continuous)
    ((PathQ.mk δ).push (principalMap f).continuous)
  unfold QP.Woven.motionQ
  rw [ht]
  exact hh

end AbsoluteHodge.Bridge
