module
public import Bridge.AffineFixed
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCompactification

/-! Keep a specified projective chart in addition to the SNC boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower
set_option maxHeartbeats 1800000

variable {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {B U : ∀ i : Scope c, SFT (S.obj i.idx)}
    {u : Unif S U} {b : Unif S B}
    {j : ∀ i, U i ⟶ B i} {ι : Type} [Finite ι]

def FullChart {T : Scheme.{0}} {A X : SFT T} (g : A ⟶ X) : Prop :=
  ∃ (L : Type) (_ : Finite L) (e : X.X ⟶ PSpace L) (k : L),
    IsClosedImmersion (prod.lift X.π e) ∧
    ∀ x, e x ∈ PSpace.chart k ↔ x ∈ Set.range g.hom

lemma chart_from_stage (hj : u.Hom b j) (e : (B ⊥).X ⟶ PSpace ι) (k : ι)
    (cl : IsClosedImmersion (prod.lift (B ⊥).π e))
    (he : ∀ x, (b.tower.map (bot_le : ⊥ ≤ ⊤) ≫ e) x ∈ PSpace.chart k ↔
      x ∈ Set.range (j ⊤).hom) :
    ∀ᶠ i in stages (Scope c), FullChart (j i) := by
  have := isFP_PSpace ι
  have := quasiSeparatedSpace_of_quasiSeparated (terminal.from (PSpace ι))
  let f (i : Scope c) : b.tower.obj i ⟶ PSpace ι := b.tower.map bot_le ≫ e
  have leg : b.tower.Logic (fun i x => f i x ∈ PSpace.chart k) := by
    refine ⟨fun i => (f i).isConstructible_preimage
      ((PSpace.isAffineOpen_chart k).isCompact.isConstructible (PSpace.chart k).isOpen),?_⟩
    intro i l il x
    have eq : b.tower.map il ≫ f i = f l :=
      (Category.assoc _ _ e).symm.trans (congrArg (fun w => w ≫ e) (b.tower.map_comp bot_le il))
    rw [← Scheme.Hom.comp_apply,eq]
  have lr := hj.cartesian.logic_range (fun i =>
    (Unif.hom_fp i (j i) u).toLocallyOfFinitePresentation)
  filter_upwards [(leg.iff lr).eventually he] with i h
  exact ⟨ι,inferInstance,f i,k,MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_prodLift_of_isPullback (b.cartesian bot_le) e) cl,h⟩

theorem spread_chart (hj : u.Hom b j) (h : FullChart (j ⊤)) :
    ∀ᶠ i in stages (Scope c), FullChart (j i) := by
  obtain ⟨L,fin,e,k,cl,eq⟩ := h
  have := isFP_PSpace L
  obtain ⟨d,hcd,get⟩ := (b.cartesian.descends_prod_lift b.lfp e
    (@IsClosedImmersion) cl).from_scope.exists
  obtain ⟨g,w,hg⟩ := get ⊥
  apply (Scope.eventually_iff_up hcd).mpr
  apply chart_from_stage (hj.res hcd) g k hg
  change ∀ x, (b.tower.map le_top ≫ g) x ∈ PSpace.chart k ↔ x ∈ Set.range (j ⊤).hom
  rw [w]
  exact eq

#print axioms spread_chart
end AbsoluteHodge.Bridge.Affine
