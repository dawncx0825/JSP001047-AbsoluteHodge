module
public import Bridge.ObsPairing

/-! Explicit level bounds and pure polarized flags on all branches. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.Spec Curves
open AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix ComplexOrder

variable {R A : Type} [CommRing R] [TopologicalSpace A] {Y : QP R}
    (h : Y.Proj) {d : ℕ} (hd : Y.Dim d) {I : Type} [Fintype I]
    (i : Y ⟶ QP.ps R I) [Mono i.hom] (s : C(A, R →+* ℂ)) {a : A} (p : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : (Y.B (s a) ℂ).slice (2*(p:ℤ)) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x, e (conjugate Y (s a) (2*(p:ℤ)) x) = star (e x))

omit [Fintype ι] [DecidableEq ι] in
theorem flags_top (x : A) (γ : πpath a x) : flags h s _ e p x γ (-p) = ⊤ := by
  refine eq_top_iff.mpr (fun v _ => (mem_flags h s _ e p γ _ v).mpr ?_)
  change (move h s _ γ (e.symm v)).val ∈ (Y.MH (s x)).F ((p : ℤ) + -p)
  rw [add_neg_cancel,(Y.MH_bounds _).f_top]
  exact trivial

omit [Fintype ι] [DecidableEq ι] in
theorem flags_bot (x : A) (γ : πpath a x) : flags h s _ e p x γ (p+1) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v hv
  change v = 0
  apply e.symm.injective
  apply (move h s _ γ).injective
  rw [map_zero,map_zero]
  exact Subtype.ext ((Y.MH_bounds _).f_bot (show 2*(p:ℤ) < p + ((p:ℤ)+1) by omega)
    (DG.mem_slice.mp (move h s _ γ (e.symm v)).property) ((mem_flags h s _ e p γ _ v).mp hv))

variable [CompactSpace (Y.space.pt (s a))]

include he in
theorem positive_family {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (hL : ∀ x y, x ⬝ᵥ (B *ᵥ y) =
      frameWeyl Y h hd (s a) (i.hom.fs _) p e x y + frameWeyl Y h hd (s a) (i.hom.fs _) p e y x)
    {c : ℝ} (hc : 0 < c) :
    ∃ D : Pairing ι, D.Q = (c:ℂ) • B ∧
      (∀ x γ, D.Pure (flags h s _ e p x γ)) ∧
      ∀ δ, (mon h s _ e δ).valᵀ * D.Q * (mon h s _ e δ).val = D.Q := by
  have hi (x : A) (γ : πpath a x) : PurePol ((c:ℂ) • B) (flags h s _ e p x γ) := by
    have : CompactSpace (Y.space.pt (s x)) := Y.space.compactSpace_pt_of_universallyClosed _
    refine pure_mul (pure_slice Y h hd (s x) (i.hom.fs _) p (back h s _ e γ)
      (back_conj h s _ e he γ) B hB ?_) hc
    intro u v
    rw [hL,weyl_back,weyl_back]
  have hs : ((c:ℂ) • B).IsSymm := by
    apply symm_of
    intro x y
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,hL,hL,add_comm]
  have h0 := hi a (PathQ.refl a)
  refine ⟨⟨_,h0.herm,invertible h0,p⟩,rfl,?_,isometry h hd i s p e hL c⟩
  exact fun x γ => mk_pure (hi x γ) hs p (flags_top h s p e x γ) (flags_bot h s p e x γ)

end AbsoluteHodge.Bridge.ObsGeom
