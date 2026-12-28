module
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import Bridge.Regular
public import Bridge.CubicalBetti
public import Bridge.SchemeOrbit
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-! The comparison on the actual single-cell Betti groups of the input scheme.
No identification of the two Hodge filtrations is built into the equivalence. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar

variable {R : Type} [CommRing R] (X : SchFT R) (hs : Smooth X.π)
    (hp : IsProjective X.π) (f : R →+* ℂ) (M : Type) [CommRing M] (n : ℤ)

def cellBetti : ((asQP X hs hp).B f M).slice n ≃ₗ[M] (Cell.single X).HB (Sp.pt f) M n := by
  let := fiber_metrizable X hs hp f
  let := fiber_slc X hs hp f
  exact (bettiHomeoLinear X hs hp f M n).trans
    ((Cubical.bettiLinear (X.pt (Sp.pt f)) M n).trans (Cell.singleB (Sp.pt f) M n X).symm)

variable {X} {Y : SchFT R}

theorem cellBetti_natural (u : X ⟶ Y) (hs' : Smooth Y.π) (hp' : IsProjective Y.π) (v) :
    cellBetti X hs hp f M n
      ((Sing.bPull ((asQPMap u hs hp hs' hp').pt f).hom.continuous M).slice n v) =
    Cell.pullB (Sp.pt f) M n (Cell.singleMap u) (cellBetti Y hs' hp' f M n v) := by
  let := fiber_metrizable X hs hp f
  let := fiber_slc X hs hp f
  let := fiber_metrizable Y hs' hp' f
  let := fiber_slc Y hs' hp' f
  apply (Cell.singleB (Sp.pt f) M n X).injective
  rw [Cell.singleB_pullB]
  simp only [cellBetti, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    bettiHomeoLinear_natural]
  exact Cubical.bettiLinear_pull M (u.an (Sp.pt f)) n _

variable (X)

theorem cellBetti_coeff {N : Type} [CommRing N] (u : M →+ N) (v) :
    cellBetti X hs hp f N n ((Sing.bCoeff _ u).slice n v) =
      (Cell.single X).postS (SFT.anFunctor (Sp.pt f)) n u (cellBetti X hs hp f M n v) := by
  let := fiber_metrizable X hs hp f
  let := fiber_slc X hs hp f
  apply (Cell.singleB (Sp.pt f) N n X).injective
  have he (z) : Cell.singleB (Sp.pt f) N n X
      ((Cell.single X).postS (SFT.anFunctor (Sp.pt f)) n u z) =
      (Betti.post (X.pt (Sp.pt f)) u).H n (Cell.singleB (Sp.pt f) M n X z) :=
    Cell.singleS_postS (SFT.anFunctor (Sp.pt f)) M u z
  rw [he]
  simp only [cellBetti, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    bettiHomeoLinear_apply, bettiHomeo_coeff]
  exact Cubical.bettiLinear_coeff (X := X.pt (Sp.pt f)) u n (bettiHomeo X hs hp f M n v)

theorem cellBetti_extend (E : Type) [Field E] [CharZero E]
    (v : ((asQP X hs hp).B f ℚ).slice n) :
    cellBetti X hs hp f E n
      (Sing.inflateN _ E n (ExtQ.emb E v)) =
      (Cell.single X).castB (Sp.pt f) n ℚ E (cellBetti X hs hp f ℚ n v) := by
  rw [Sing.inflateN_emb]
  exact cellBetti_coeff X hs hp f ℚ n (algebraMap ℚ E).toAddMonoidHom v

end AbsoluteHodge.Bridge
