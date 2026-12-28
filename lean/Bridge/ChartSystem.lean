module
public import Bridge.ChartChoose
public import Bridge.RelativeSections
public import OAI.NumberTheory.Transcendence.Geo.Proj.Renders
public import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

/-- The last coordinate cuts the prescribed member. The horizontal coordinates
contain a projective embedding and quadratic monomials for another embedding. -/
structure System (X : SchFT K) (L : X.X.Line) (d : Option ι → X.X.Raw) : Prop where
  reg : ∀ i, L.Reg (d i)
  full : ∃ (κ : Type) (_ : Finite κ) (s : κ → X.X.Raw) (h : L.Generates s),
    IsImmersion (prod.lift X.π h.hom) ∧ ∀ i, ∃ j, d (some j) = s i
  quad : ∃ (κ : Type) (_ : Fintype κ) (g : X.X ⟶ PSpace κ) (s : κ → X.X.Raw),
    Mono (prod.lift X.π g) ∧ PSpace.HasCoords g s ∧
    ∀ k : Fin 2 → κ, ∃ j, d (some j) = ∏ a, s (k a)

variable {d : Option ι → X.X.Raw} (S : System X L d)
  (b : Y.X ⟶ X.X) (hb : ∀ z, IsUnit (d none (b z)))

def perturb (S : System X L d) (b : Y.X ⟶ X.X) (hb : ∀ z, IsUnit (d none (b z))) :
    Perturbation ι Y where
  g := 0
  h j := b.rawMap (d (some j) * - X.X.rinv (d none))
  reg_g := Y.X.regOn_zero _
  reg_h j := by
    rw [mul_neg,map_neg]
    exact (show Y.X.RegOn univ _ from fun z _ =>
      ((S.reg (some j) _).mul_rinv (S.reg none _) (hb z)).map b z).neg

theorem renders {U : SchFT K} (i : U ⟶ X) [IsOpenImmersion i.hom]
    (r : K →+* ℂ) (f : Y.X ⟶ U.X) (sq : IsPullback f Y.π U.π (Sp.map r)) (e : b = f ≫ i.hom) :
    Y.Renders (perturb S b hb).h := by
  obtain ⟨κ,ft,g,s,m,c,p⟩ := S.quad
  have : Mono (prod.lift U.π (i.hom ≫ g)) := by
    rw [← i.over,← prod.comp_lift]
    infer_instance
  have : Mono (prod.lift Y.π (b ≫ g)) := by
    rw [e,Category.assoc]
    exact (isPullback_prodLift_of_isPullback sq _).mono_snd_of_mono
  let u := b.rawMap (-X.X.rinv (d none))
  have hu z : IsUnit (u z) := by
    apply (b.isUnit_rawMap ..).mpr
    exact (IsUnit.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv (hb z)))).neg
  apply (renders_quadratic (c.comp b) _ hu).of_subfamily
  intro k
  obtain ⟨j,h⟩ := p k
  exact ⟨j,by simp [perturb,h,u]⟩

#print axioms renders
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
