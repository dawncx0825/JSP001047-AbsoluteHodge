module
public import Bridge.OrbitRealArc

/-! Coefficients of the chosen arc over the original base algebra.
There is one common denominator over the rationals, valid for every
evaluation of the three prescribed coefficient vectors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Arc
open Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M

variable {ι K : Type} [Fintype ι] [CommRing K] [Algebra ℚ K]

abbrev Data (ι K : Type) := (ι → K) × K

def component (A : Data ι K) : Option ι → K
  | none => A.2
  | some i => A.1 i

def atPoint (s : K →ₐ[ℚ] ℂ) (A : Data ι K) : Space ι := (s ∘ A.1,s A.2)

def scaled (k : ℕ) (F : ℚ[X]) : ℚ[X] := F.comp ((X-2)*(k : ℚ[X]))

theorem scaled_value (s : K →ₐ[ℚ] ℂ) (k : ℕ) (F : ℚ[X]) (z : ℂ) :
    eval₂ (s : K →+* ℂ) z ((scaled k F).map (algebraMap ℚ K)) = aeval (zoom k z) F := by
  rw [eval₂_map,s.comp_algebraMap,← aeval_def,scaled,aeval_comp]
  simp [zoom,map_ofNat]

def topPoly (A B D : K) (k : ℕ) (F Q : ℚ[X]) : K[X] :=
  let q := (scaled k Q).map (algebraMap ℚ K)
  let p := (scaled k F).map (algebraMap ℚ K)
  C A * q + X * (C B * q + X * ((2-X) * C (D-A-B) * q +
    (X-1) * C (algebraMap ℚ K (1/4)) * (p - C (A + 2 * B) * q)))

private theorem value_top (s : K →ₐ[ℚ] ℂ) (A B D : K) (k : ℕ) (F Q : ℚ[X]) (z : ℂ)
    (h : aeval (zoom k z) Q ≠ 0) :
    eval₂ (s : K →+* ℂ) z (topPoly A B D k F Q) / aeval (zoom k z) Q =
      s A + z * (s B + z * ((2-z) * (s D-s A-s B) + (z-1) *
        ((1/4 : ℂ) * (aeval (zoom k z) F / aeval (zoom k z) Q - s A - 2 * s B)))) := by
  simp only [topPoly,eval₂_add,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,
    scaled_value,AlgHom.coe_toRingHom,map_add,map_sub,map_mul,
    map_ofNat,AlgHom.commutes]
  norm_num
  field_simp
  ring

def poly (A B D : Data ι K) (b : Bubble ι) (k : ℕ) (i : Option ι) : K[X] :=
  topPoly (component A i) (component B i) (component D i) k
    (component (b.P,b.R) i) b.Q

theorem value (s : K →ₐ[ℚ] ℂ) (A B D : Data ι K) (b : Bubble ι) (k : ℕ) {z : ℂ}
    (h : regular b k z) (i : Option ι) :
    eval₂ (s : K →+* ℂ) z (poly A B D b k i) / aeval z (scaled k b.Q) =
      component (curve (atPoint s A) (atPoint s B) (atPoint s D) b k z) i := by
  have he : aeval z (scaled k b.Q) = aeval (zoom k z) b.Q := by
    rw [scaled,aeval_comp];simp [zoom,map_ofNat]
  rw [he,poly,value_top s _ _ _ k _ b.Q z h]
  cases i <;> rfl

end AbsoluteHodge.Bridge.Disk.Arc
