module
public import Bridge.CubicalNatural
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar

/-! Natural comparison of the two singular cohomology theories through
the constant sheaf. Both theories use the given topology of the same space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Cubical
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Topology TopologicalSpace

variable (X : Type) [TopologicalSpace X] [MetrizableSpace X] [StronglyLocallyContractibleSpace X]
variable (M : Type) [AddCommGroup M]

theorem regular : Betti.BettiRegular X := ⟨inferInstance, inferInstance⟩

/-- Cubical and simplicial singular cohomology with any abelian coefficients. -/
def betti (i : ℤ) : (Sing.Betti X M).slice i ≃+ Betti.cohom M X i :=
  (equiv X M i).trans (AddEquiv.ofBijective (Betti.shBet M X i) (regular X).bijective_shBet)

theorem betti_apply (i : ℤ) (x : (Sing.Betti X M).slice i) :
    betti X M i x = Betti.shBet M X i (equiv X M i x) := rfl

variable {X M} {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]
  [StronglyLocallyContractibleSpace Y] {N : Type} [AddCommGroup N]

theorem betti_pull (f : C(X,Y)) (i : ℤ) (x : (Sing.Betti Y M).slice i) :
    betti X M i ((Sing.bPull f.continuous M).slice i x) =
      (Betti.pull M f).H i (betti Y M i x) := by
  rw [betti_apply, equiv_pull, betti_apply]
  exact ((regular X).shBet_eq ..).mpr (((regular Y).zig_shBet _).pull f)

theorem betti_coeff (u : M →+ N) (i : ℤ) (x : (Sing.Betti X M).slice i) :
    betti X N i ((Sing.bCoeff X u).slice i x) =
      (Betti.post X u).H i (betti X M i x) := by
  rw [betti_apply, equiv_coeff, betti_apply]
  exact ((regular X).shBet_eq ..).mpr (((regular X).zig_shBet _).post u)

theorem betti_smul {R : Type} [CommRing R] [Module R M] (r : R) (i : ℤ)
    (x : (Sing.Betti X M).slice i) :
    betti X M i (r • x) = r • betti X M i x := by
  have h : (Sing.bCoeff X (AddMonoidHom.smul r)).slice i x = r • x :=
    Subtype.ext (Sing.bCoeff_scale r x.val)
  rw [← h, betti_coeff]
  rfl

/-- The natural comparison is linear for any compatible scalar action. -/
def bettiModule (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (i : ℤ) : (Sing.Betti X M).slice i ≃ₗ[R] Betti.cohom M X i :=
  { betti X M i with map_smul' := fun r x => betti_smul r i x }

abbrev bettiLinear (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (R : Type) [CommRing R] (i : ℤ) :
    (Sing.Betti X R).slice i ≃ₗ[R] Betti.cohom R X i :=
  bettiModule X R R i

theorem bettiLinear_pull (R : Type) [CommRing R] (f : C(X,Y)) (i : ℤ)
    (x : (Sing.Betti Y R).slice i) :
    bettiLinear X R i ((Sing.bPull f.continuous R).slice i x) =
      (Betti.pull R f).H i (bettiLinear Y R i x) :=
  betti_pull f i x

theorem bettiLinear_coeff {R S : Type} [CommRing R] [CommRing S] (u : R →+ S) (i : ℤ)
    (x : (Sing.Betti X R).slice i) :
    bettiLinear X S i ((Sing.bCoeff X u).slice i x) =
      (Betti.post X u).H i (bettiLinear X R i x) :=
  betti_coeff u i x

end AbsoluteHodge.Bridge.Cubical
