module
public import Bridge.ObsMove

/-! A fixed relative projective embedding gives a monodromy-invariant
polarization in a fixed Betti frame, up to a positive constant. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.Spec Curves
open AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    {F : Filtration ι}

theorem pairing_ext {D : Matrix ι ι ℂ} (h : ∀ x y, x ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ (D *ᵥ y)) :
    B = D := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem symm_of (h : ∀ x y, x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x)) : B.IsSymm := by
  apply pairing_ext
  intro x y
  rw [Matrix.mulVec_transpose,dotProduct_comm,← Matrix.dotProduct_mulVec,h]

theorem pure_mul (h : PurePol B F) {c : ℝ} (hc : 0 < c) : PurePol ((c:ℂ) • B) F := by
  refine ⟨?_,h.anti,h.top,h.bot,h.decomp,?_,?_⟩
  · change ((c:ℂ) • B)ᴴ = _
    rw [Matrix.conjTranspose_smul,h.herm.eq,Complex.star_def,Complex.conj_ofReal]
  · intro p x y hx hy
    rw [Matrix.smul_mulVec,dotProduct_smul,h.orth p hx hy,smul_zero]
  · intro p x hx hy hn
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_left_comm]
    exact mul_pos (by exact_mod_cast hc) (h.pos p hx hy hn)

variable {R A : Type} [CommRing R] [TopologicalSpace A] {Y : QP R}
    (h : Y.Proj) {d : ℕ} (hd : Y.Dim d) {I : Type} [Fintype I]
    (i : Y ⟶ QP.ps R I) [Mono i.hom] (s : C(A, R →+* ℂ)) {a x : A} (p : ℤ)
    (e : (Y.B (s a) ℂ).slice (2*p) ≃ₗ[ℂ] (ι → ℂ))
    [CompactSpace (Y.space.pt (s a))]

omit [DecidableEq ι] [Fintype ι] in
theorem weyl_back [CompactSpace (Y.space.pt (s x))] (γ : πpath a x) (u v : ι → ℂ) :
    frameWeyl Y h hd (s x) (i.hom.fs _) p (back h s (2*p) e γ) u v =
      frameWeyl Y h hd (s a) (i.hom.fs _) p e u v :=
  pairing_motion i h.woven.universal (γ.push s.continuous) h hd p
    (e.symm u).val (e.symm v).val

omit [DecidableEq ι] [Fintype ι] in
theorem weyl_loop (δ : πpath a a) (u v : ι → ℂ) :
    frameWeyl Y h hd (s a) (i.hom.fs _) p e
      (e (move h s (2*p) δ (e.symm u))) (e (move h s (2*p) δ (e.symm v))) =
      frameWeyl Y h hd (s a) (i.hom.fs _) p e u v := by
  change weylForm _ _ _ _ _ _ (e.symm (e _)).val (e.symm (e _)).val = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact weyl_back h hd i s p e δ u v

theorem isometry (hB : ∀ x y, x ⬝ᵥ (B *ᵥ y) =
      frameWeyl Y h hd (s a) (i.hom.fs _) p e x y + frameWeyl Y h hd (s a) (i.hom.fs _) p e y x)
    (c : ℝ) (δ : πpath a a) :
    (mon h s (2*p) e δ).valᵀ * ((c:ℂ) • B) * (mon h s (2*p) e δ).val = (c:ℂ) • B := by
  apply pairing_ext
  intro x y
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,
    hB,hB,mon_apply,mon_apply,weyl_loop,weyl_loop]

end AbsoluteHodge.Bridge.ObsGeom
