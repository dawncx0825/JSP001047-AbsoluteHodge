module
public import Bridge.KernelLow
public import Bridge.KernelSeam
/-! Specialization detection on a genuine moving pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Metric Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K} {W : SchFT K}

theorem punctured {p : K[X]} (hp : p.eval 1 ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → p.eval₂ s z ≠ 0 := by
  apply eventually_nhdsWithin_iff.mp
  apply nhdsNE_le_cofinite
  refine mem_cofinite.mpr ?_
  have ne : p ≠ 0 := fun h => hp (by rw [h,eval_zero])
  refine (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := s) ne)).subset ?_
  intro z hz
  change eval z _ = _
  rw [Polynomial.eval_map]
  exact not_not.mp hz

theorem uncut {p : K[X]} (hp : p.eval 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), p.eval₂ s z ≠ 0 := by
  have ne : p ≠ 0 := fun h => hp (by rw [h,eval_zero])
  have good : ∀ᶠ z in 𝓝[≠] (0:ℂ), p.eval₂ s z ≠ 0 := by
    apply nhdsNE_le_cofinite
    refine mem_cofinite.mpr ?_
    refine (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := s) ne)).subset ?_
    intro z hz
    change eval z _ = _
    rw [Polynomial.eval_map]
    exact not_not.mp hz
  filter_upwards [eventually_nhdsWithin_iff.mp good] with z hz
  by_cases h : z = 0
  · subst z
    rw [← map_zero s,eval₂_at_apply]
    exact fun eq => hp (s.injective eq)
  · exact hz h

variable {I J : (family Y).X.IdealSheafData}
    (a : forget (total I) ⟶ W) [IsOpenImmersion a.hom]
    [Smooth Y.π] [IsProjective Y.π] [AnalyticMoves] {d : ℕ}
    {b g h : Y.X.Raw} {u : (family Y).X.Raw} {ι κ : Type}
    {D : ι → Y.X.IdealSheafData} {F : κ → Y.X.IdealSheafData}

theorem detect (wl : WeakLefschetz.Compact)
    (dim : ∀ z, Y.π.rdim z = d+1)
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    (l : ∀ x, J.stalk x = Ideal.span {slope Y b g h u x})
    {L : Y.X.Line} (hl : L.IsVeryAmple Y.π)
    (ha : ((projY Y).lineMap L).Reg (slope Y b g h u))
    (units : ∀ z, IsUnit (b z) ↔ ∀ i, z ∉ (D i).support)
    {r p q : K[X]} (ok : ∀ x, IsUnit (Sp.raw r ((family Y).π x)) →
      (family Y).π.SNCAt x (combined J D))
    (smooth : ∀ x, IsUnit (Sp.raw p ((family Y).π x)) → (family Y).π.SNCAt x (combined I F))
    (van : Subsingleton (piece (exterior s I a (slope Y b g h u) q) univ d))
    {δ : ℝ} (pos : 0 < δ) (nr : ∀ z ∈ ball (0:ℂ) δ, r.eval₂ s z ≠ 0)
    (nq : ∀ z ∈ ball (0:ℂ) δ, q.eval₂ s z ≠ 0)
    (np : ∀ z ∈ ball (0:ℂ) δ, z ≠ 0 → p.eval₂ s z ≠ 0)
    (noOne : 1 ∉ ball (0:ℂ) δ) :
    Detection (clock s a) (exterior s I a (slope Y b g h u) q) δ d := by
  have := IsProjective.isProper Y.π
  have : IsProper (family Y).π := MorphismProperty.of_isPullback (P := @IsProper)
    (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  have := projective_total I
  have := IsProjective.isProper (total I).π
  have good (x : (total I).X) (hx : IsUnit (Sp.raw p ((total I).π x))) :
      (total I).π.SmoothAt x ∧ (total I).π.rdim x = d := by
    have eq : incl I ≫ (family Y).π = (total I).π := ((family Y).closedImm I).over
    have k := cut_stratum I F dim x
      (smooth _ (by rw [← comp_apply,eq];exact hx))
    exact ⟨k.1.smoothAt,k.2⟩
  have bound {U : Set ℂ} (sub : U ⊆ ball (0:ℂ) δ) (cv : Convex ℝ U)
      {w} (hw : w ∈ U) := seam_pull s a e l ha units ok
        (fun z hz => nr z (sub hz)) (fun z hz => nq z (sub hz)) (fun h => noOne (sub h)) cv hw
  refine ⟨pos,fun U ho hi => clock_open s a ho (fun m => noOne (hi m)),
    fiber_closed s a _ zero_ne_one,van,fun _ h => bound (subset_refl _) (convex_ball ..) h,?_,?_⟩
  · intro z hz ne
    exact low s a z wl (fun h => noOne (h ▸ hz))
      (incl I ⁻¹ᵁ patch Y (slope Y b g h u) q) ((affine_patch hl ha q).preimage (incl I))
      (np z hz ne) good
  · intro U hu z hz j
    have abs := full s a (fun m => noOne (hu.small m)) hz hu.convex
      (fun y hy x hx => (good _ ((unit_at s hx p).mpr
        (np y (hu.small hy) (fun h => hu.punctured (h ▸ hy))))).1)
    exact (relPullH_bijective ℚ (face _ _) (face _ _) (Support.inc (place hz (clock s a)))
      (rim _ (place hz (clock s a))) rfl abs (bound hu.small hu.convex hz) j).injective

#print axioms detect
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
