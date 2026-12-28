module
public import Bridge.ObsLattice

/-! Integral Betti monodromy, realized in the basis of the integral image. -/
@[expose] public noncomputable section
set_option maxHeartbeats 520000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence Curves
open Module AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix

variable {R A : Type} [CommRing R] [TopologicalSpace A] {Y : QP R} (h : Y.Proj)
    (s : C(A,R →+* ℂ)) (a : A) (n : ℤ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ ((Y.B (s a) ℚ).slice n))

theorem move_intPart (δ : πpath a a) (v : Y.B (s a) ℤ) :
    move h s n δ (scalarBetti (T := Y) (intPart n v)) =
      scalarBetti (T := Y) (intPart n (h.woven.motionQ ℤ (δ.push s.continuous) v)) := by
  let γ := δ.push s.continuous
  let g := (Int.castRingHom ℚ).toAddMonoidHom
  let k := (algebraMap ℚ ℂ).toAddMonoidHom
  let T := h.woven.universal
  let t := Y.pt (s a)
  apply Subtype.ext
  change T.motionQ ℂ γ (bCoeff t k ((Y.B (s a) ℚ).part n (bCoeff t g v))) =
    bCoeff t k ((Y.B (s a) ℚ).part n (bCoeff t g (T.motionQ ℤ γ v)))
  rw [T.motionQ_bCoeff,← DG.Hom.part_apply₀,T.motionQ_bCoeff]

theorem mon_int (hb : ∀ i, ∃ x : Y.B (s a) ℤ, intPart n x = b i)
    (hb' : ∀ x : Y.B (s a) ℤ, ∃ c : ι → ℤ, intPart n x = ∑ i, c i • b i)
    (δ : πpath a a) (i j : ι) :
    ∃ m : ℤ, (m:ℂ) = (mon h s n (coords Y (s a) n b) δ).val i j := by
  let e := coords Y (s a) n b
  obtain ⟨x,hx⟩ := hb j
  let y := h.woven.motionQ ℤ (δ.push s.continuous) x
  obtain ⟨c,hc⟩ := hb' y
  refine ⟨c i,?_⟩
  change _ = (LinearMap.toMatrix' (loop h s n e δ).toLinearMap) i j
  rw [LinearMap.toMatrix'_apply]
  change _ = e (move h s n δ (e.symm (Pi.single j 1))) i
  have eq : e.symm (Pi.single j 1) = scalarBetti (T := Y) (intPart n x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,hx,coords_basis]
  rw [eq,move_intPart]
  change _ = coords Y (s a) n b (scalarBetti (T := Y) (intPart n y)) i
  rw [coords_rat,hc,map_sum]
  simp [Finsupp.single_apply]

end AbsoluteHodge.Bridge.ObsGeom
