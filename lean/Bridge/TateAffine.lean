module
public import Bridge.TateLine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! One genuine smooth affine middle cohomology system for both rows.
Only the original rail and projective geometry are needed to produce it. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2400000
variable {W V H : Hall} {I : Type} [Fintype I] [DecidableEq I] {p d n : ℕ}

theorem row_nonempty {X : Panel 2 W I} {A : HodgeSystem 2 W (Fin n × Unit)}
    (h : BothRows X p A) : Nonempty (Fin n) := by
  obtain ⟨J,U,a,b,mono,epi⟩ := h.2
  by_contra! he
  have : IsEmpty (Fin n) := he
  have inj : Function.Injective a.β.mulVec := mono
  have sur : Function.Surjective b.β.mulVec := epi
  have := inj.subsingleton
  have t : Subsingleton (Option I → ℚ) := sur.subsingleton
  exact one_ne_zero (congrFun (t.elim 1 0) none : (1:ℚ) = 0)

theorem single_affine {Y : QP V.A} (proj : Y.Proj) (dim : Y.Dim d)
    {m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ))}
    {A : Panel 2 V (Fin n)} (hm : m.DefinesRail A.toHodgeSystem)
    (F : Pass H V) (inj : Function.Injective H.a) :
    ∃ (D : Hall) (f : Pass D H), f.Pointed ∧ Function.Injective D.a ∧
      MiddleSource (A.pull (F.comp f)) p := by
  suffices dual : DualPiece (A.pull F) p by
    obtain ⟨g,_⟩ := from_point H
    obtain ⟨D,f,hf,gen,src⟩ :=
      (product_of_dual (degree_one H) ((degree_two H.E).pull g) dual).ordinary.cut
    rw [← Panel.pull_comp] at src
    exact ⟨D,f,hf,gen,src⟩
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let Z := asSFT Y
  have : Smooth Z.π := Y.smooth
  have : IsProjective Z.π := asSFT_projective Y proj
  have dz : ∀ z, Z.π.rdim z = d :=
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim (f := Z.π) (n := d)).mp dim |>.2
  let T := Z.baseChange (Sp.map F.ψ)
  let x := Z.cart (Sp.map F.ψ)
  have sm : Smooth T.π := MorphismProperty.of_isPullback (P := @Smooth) x.pb inferInstance
  have pr : IsProjective T.π :=
    MorphismProperty.of_isPullback (P := @IsProjective) x.pb inferInstance
  have dt (y : T.X) : T.π.rdim y = d :=
    (Scheme.Hom.rdim_baseChange x.pb y).trans (dz _)
  have hc := Cell.Along.isCart_singleCart x
  have hz := (geometric_source Y proj).compatible
  obtain ⟨u,w⟩ := BettiMarkingLaws.pull m F _ hc
  have hs := MarkedGeneratorLaws.rail_pull hz hc w hm
  exact dual_projective projective_duality inj dt hs

def AffineSeed : Prop :=
  ∀ (W : Hall), Function.Injective W.a →
  ∀ (Z : SchFT W.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking W (Fin n) (Cell.single Z) (2*(a:ℤ))) (A : HodgeSystem 2 W (Fin n)),
    0 < a → Smooth Z.π → IsAffine Z.X → (∀ z, Z.π.rdim z = 2*a) →
    (∀ s, Nonempty (Z.pt (W.seat (W.loc s)))) →
    Compatible (Cell.single Z) → b.Lattice → b.DefinesRail A →
    A.Integral → A.BettiIntegral →
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ ((middleTwist A a).pull f).Seeded

theorem seed_suffices (h : AffineSeed) : CuspSpreading := by
  intro V Y proj d dim p n m b X hl hm geo sound hi int H F pt inj
  obtain ⟨D,f,hf,gen,Z,a,l,k,A,ha,sm,aff,dz,comp,lat,rail,j,t,both⟩ :=
    single_affine (A := X) proj dim hm.toDefinesRail F inj
  have := row_nonempty both
  obtain ⟨M,v,hv,s⟩ := h D gen Z a l k A ha sm aff dz (marked_nonempty k) comp lat rail j t
  have r := both.pull v
  refine ⟨M,f.comp v,hf.comp hv,?_⟩
  simp only [Panel.pull_comp] at r ⊢
  exact ⟨s.of_sq r.1,s.of_sq r.2⟩

theorem absolute_of_affine_seed (h : AffineSeed) : JSP001047 :=
  absolute_of_cusp (seed_suffices h)

#print axioms single_affine
#print axioms seed_suffices
#print axioms absolute_of_affine_seed
#check absolute_of_affine_seed
end AbsoluteHodge.Bridge.RankTest.Tate
