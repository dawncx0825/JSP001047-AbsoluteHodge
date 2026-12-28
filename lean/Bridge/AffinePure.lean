module
public import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Proj.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

public import Bridge.AffineSliceAll
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.Geo.Betti.RelVanishing
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! Use the constant rank of the Jouanolou bundle, even for
disconnected or empty input. No connectedness of the result is asserted. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti SFT
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [CharZero K] (X : SchFT K) [Smooth X.π]
    [IsQuasiProjective X.π]

theorem pure_slice {d : ℕ} (dim : ∀ x, X.π.rdim x = d) (m : ℕ) :
    ∃ (Y : SchFT K) (f : Y ⟶ X), Smooth Y.π ∧ IsAffine Y.X ∧
      (∀ y, Y.π.rdim y = m) ∧ ∀ (t : K →+* ℂ) (i : ℤ), i ≤ m →
        Function.Injective (pullH ℚ (f.an (Sp.pt t)) i) := by
  obtain ⟨_,h⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨A,p,n,aff,sm,triv⟩ := h.jouanolou
  have b : p.LocallyAffineSpace := fun x => by
    obtain ⟨U,hU,e⟩ := triv x
    exact ⟨U,hU,n,e⟩
  have : IsSFT (p ≫ X.π) := {}
  let B : SchFT K := ⟨A,p ≫ X.π⟩
  let q : B ⟶ X := ⟨p,rfl⟩
  have dn (y : A) : p.rdim y = n := by
    obtain ⟨U,hy,a,e⟩ := triv (p y)
    let z : (p ⁻¹ᵁ U).toScheme := ⟨y,hy⟩
    have eq := Scheme.Hom.rdim_baseChange (isPullback_morphismRestrict p U).flip z
    rw [← e,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,zero_add,
      AffineSpace.rdim,Nat.card_fin] at eq
    exact eq.symm
  have db (y : B.X) : B.π.rdim y = n+d := by
    change (p ≫ X.π).rdim y = n+d
    rw [Scheme.Hom.rdim_comp,dn,dim]
  have : IsAffine B.X := aff
  have : Smooth B.π := inferInstanceAs (Smooth (p ≫ X.π))
  let π := 𝔸(Fin m; B.X) ↘ B.X
  have : IsSFT (π ≫ B.π) := {}
  let C' : SchFT K := ⟨_,π ≫ B.π⟩
  let pr : C' ⟶ B := ⟨π,rfl⟩
  let z := AffineSpace.homOfVector (𝟙 B.X) (fun _ : Fin m => 0)
  have hz : z ≫ π = 𝟙 B.X := AffineSpace.homOfVector_over ..
  let j : B ⟶ C' := ⟨z,by change z ≫ π ≫ B.π = _; rw [← Category.assoc,hz,Category.id_comp]⟩
  have hj : j ≫ pr = 𝟙 B := by ext1; exact hz
  have dc (y : C'.X) : C'.π.rdim y = m+(n+d) := by
    change (π ≫ B.π).rdim y = m+(n+d)
    rw [Scheme.Hom.rdim_comp,db,AffineSpace.rdim,Nat.card_fin]
  have : IsAffine C'.X := isAffine_of_isAffineHom π
  have : Smooth C'.π := inferInstanceAs (Smooth (π ≫ B.π))
  have : IsQuasiProjective C'.π := .of_affine _
  have cut : WeakLefschetz.StrongSlice := WeakLefschetz.StrongSlice.assemblyStep Resolution.assembled
    WeakLefschetz.Boundary.assembled
  obtain ⟨Y,g,_,closed,_,sy,dy,van⟩ := cut C' _ dc (ι := Empty) Empty.elim m
    (Nat.le_add_right ..)
  refine ⟨Y,g ≫ pr ≫ q,sy,isAffine_of_isAffineHom g.hom,dy,fun t i hi => ?_⟩
  rw [comp_an,pullH_comp]
  apply Function.Injective.comp ((relCohom_zero_iff (sub_add_cancel i 1)).mp (van t i hi)).2
  rw [comp_an,pullH_comp]
  have ip : Function.Injective (pullH ℚ (pr.an (Sp.pt t)) i) := by
    apply Function.LeftInverse.injective (g := pullH ℚ (j.an (Sp.pt t)) i)
    intro v
    rw [← pullH_comp_apply,← comp_an,hj,id_an,pullH_id]
    rfl
  apply ip.comp
  let s := Sp.pt t
  have soft : SoftMap (q.pt (s := s)) :=
    b.soft_pt.restrict (p := fun x => X.π.pt x = s)
      (q := fun y => (p ≫ X.π).pt y = s)
      (fun y => by rw [Scheme.pt.pt_comp])
  have := Geo.SASpace.metrizable Set.univ (X.pt s)
  obtain ⟨σ,e⟩ := soft.section_exists
  apply Function.LeftInverse.injective (g := pullH ℚ σ i)
  intro v
  rw [← pullH_comp_apply,show (q.an s).comp σ = ContinuousMap.id _ from
    ContinuousMap.ext e,pullH_id]
  rfl

#print axioms pure_slice
end AbsoluteHodge.Bridge.Affine
