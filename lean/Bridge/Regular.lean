module
public import Bridge.Points
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TransportFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.QDG

/-! Regularity of the same complex fiber on both sides and functorial
transport of cubical cohomology along the comparison homeomorphism. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence.Betti (BettiRegular)

variable {R : Type} [CommRing R] (X : SchFT R) (hs : Smooth X.π)
  (hp : IsProjective X.π) (f : R →+* ℂ)

include hs hp in
theorem fiber_regular : BettiRegular (X.pt (Sp.pt f)) :=
  BettiRegular.homeomorph ⟨inferInstance, inferInstance⟩ (asQPHomeo X hs hp f)

include hs hp in
theorem fiber_metrizable : MetrizableSpace (X.pt (Sp.pt f)) :=
  (fiber_regular X hs hp f).metrizable

include hs hp in
theorem fiber_slc : StronglyLocallyContractibleSpace (X.pt (Sp.pt f)) :=
  (fiber_regular X hs hp f).slc

section
variable (M : Type) [AddCommGroup M] (n : ℤ)

/-- Pull back along the inverse homeomorphism to express the class on the
original analytic fiber. -/
def bettiHomeo : (Sing.Betti ((asQP X hs hp).pt f) M).slice n ≃+
    (Sing.Betti (X.pt (Sp.pt f)) M).slice n :=
  AddEquiv.ofBijective (Sing.bPull (asQPHomeo X hs hp f).symm.continuous M |>.slice n)
    ((DG.Hom.bijective_iff_slice _).mp (Sing.bPull_homeo (asQPHomeo X hs hp f).symm M) n)

theorem bettiHomeo_apply (v) :
    bettiHomeo X hs hp f M n v =
      (Sing.bPull (asQPHomeo X hs hp f).symm.continuous M).slice n v := rfl

theorem bettiHomeo_symm_apply (v) :
    (bettiHomeo X hs hp f M n).symm v =
      (Sing.bPull (asQPHomeo X hs hp f).continuous M).slice n v := by
  apply (bettiHomeo X hs hp f M n).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  let e := asQPHomeo X hs hp f
  change v.val = Sing.bPull e.symm.continuous M (Sing.bPull e.continuous M v.val)
  rw [Sing.bPull_bPull, Sing.bPull_congr _ continuous_id M (fun x => e.apply_symm_apply x),
    Sing.bPull_id, DG.id_apply]

def bettiHomeoQ : (Sing.Betti ((asQP X hs hp).pt f) ℚ).slice n ≃ₗ[ℚ]
    (Sing.Betti (X.pt (Sp.pt f)) ℚ).slice n :=
  LinearEquiv.ofBijective (Sing.bPull (asQPHomeo X hs hp f).symm.continuous ℚ |>.sliceQ n)
    (bettiHomeo X hs hp f ℚ n).bijective

theorem bettiHomeoQ_apply (v) :
    bettiHomeoQ X hs hp f n v = bettiHomeo X hs hp f ℚ n v := rfl

theorem bettiHomeo_coeff {N : Type} [AddCommGroup N] (u : M →+ N) (v) :
    bettiHomeo X hs hp f N n ((Sing.bCoeff _ u).slice n v) =
      (Sing.bCoeff _ u).slice n (bettiHomeo X hs hp f M n v) :=
  Subtype.ext (Sing.bPull_bCoeff (asQPHomeo X hs hp f).symm.continuous u v.val)

variable {X} {Y : SchFT R}

/-- Naturality of the comparison on cubical cohomology for scheme maps. -/
theorem bettiHomeo_natural (u : X ⟶ Y) (hs' : Smooth Y.π) (hp' : IsProjective Y.π) (v) :
    bettiHomeo X hs hp f M n
      ((Sing.bPull ((asQPMap u hs hp hs' hp').pt f).hom.continuous M).slice n v) =
    (Sing.bPull (u.continuous_pt (Sp.pt f)) M).slice n (bettiHomeo Y hs' hp' f M n v) := by
  apply Subtype.ext
  change Sing.bPull (asQPHomeo X hs hp f).symm.continuous M
    (Sing.bPull ((asQPMap u hs hp hs' hp').pt f).hom.continuous M v.val) =
    Sing.bPull (u.continuous_pt (Sp.pt f)) M
      (Sing.bPull (asQPHomeo Y hs' hp' f).symm.continuous M v.val)
  rw [Sing.bPull_bPull, Sing.bPull_bPull]
  refine congrArg (fun g : (Sing.Betti ((asQP Y hs' hp').pt f) M).Hom
    (Sing.Betti (X.pt (Sp.pt f)) M) => g v.val)
    (Sing.bPull_congr (((asQPMap u hs hp hs' hp').pt f).hom.continuous.comp
      (asQPHomeo X hs hp f).symm.continuous)
      ((asQPHomeo Y hs' hp' f).symm.continuous.comp (u.continuous_pt (Sp.pt f))) M ?_)
  intro x
  apply (asQPHomeo Y hs' hp' f).injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  exact (asQPHomeo_natural u hs hp hs' hp' f _).trans
    (congrArg u.pt ((asQPHomeo X hs hp f).apply_symm_apply x))

end
variable (M : Type) [CommRing M] (n : ℤ)

def bettiHomeoLinear : (Sing.Betti ((asQP X hs hp).pt f) M).slice n ≃ₗ[M]
    (Sing.Betti (X.pt (Sp.pt f)) M).slice n :=
  LinearEquiv.ofBijective ((Sing.bPull_linear (asQPHomeo X hs hp f).symm.continuous M M).slice n)
    (bettiHomeo X hs hp f M n).bijective

theorem bettiHomeoLinear_apply (v) :
    bettiHomeoLinear X hs hp f M n v = bettiHomeo X hs hp f M n v := rfl

variable {X} {Y : SchFT R}

theorem bettiHomeoLinear_natural (u : X ⟶ Y) (hs' : Smooth Y.π) (hp' : IsProjective Y.π) (v) :
    bettiHomeoLinear X hs hp f M n
      ((Sing.bPull ((asQPMap u hs hp hs' hp').pt f).hom.continuous M).slice n v) =
    (Sing.bPull (u.continuous_pt (Sp.pt f)) M).slice n (bettiHomeoLinear Y hs' hp' f M n v) :=
  bettiHomeo_natural hs hp f M n u hs' hp' v

end AbsoluteHodge.Bridge
