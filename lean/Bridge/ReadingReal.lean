module
public import Bridge.ReadingDescent
public import Bridge.CuspWeightRepresentative
public import Bridge.CuspFlagRepresentative
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
/-! The actual marked compact cohomology class, at every point of
the base marking space, with both filtrations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))

open Disk Disk.Shore.Compact Groups
attribute [local instance] ArtinKit.assembled
variable (y : W.Mark)
local notation "G₀" => overMark M y

open Analytic Geo Form Topology Set
set_option quotPrecheck false
local notation "q₀" => (W.loc y).toRingHom
local notation "g₀" => Sp.map q₀
local notation "t₀" => Sp.pt (RingHom.id ℂ)
local notation "c₀" => (G₀).X.cart g₀
local notation "l₀" => afterPt q₀
local notation "v₀" => (G₀).bdryAlg.baseChange g₀
local notation "w₀" => SFT.comm_baseChange (G₀).bdryAlg g₀

open Filter
local notation "Z₀" => (G₀).X.baseChange g₀
abbrev boundarySource := ((G₀).X.closedSub
  (Scheme.IdealSheafData.vanishingIdeal (G₀).U.compl)).baseChange g₀

theorem smooth_proj :
    Smooth (Z₀).π ∧ IsProjective (Z₀).π ∧ IsClosedImmersion (v₀).hom ∧
    IsProjective (boundarySource M y).π := by
  have sx : Smooth (Z₀).π := MorphismProperty.of_isPullback (P := @Smooth) (c₀).pb
    (G₀).M.snc.smooth
  have px : IsProjective (Z₀).π :=
    MorphismProperty.of_isPullback (P := @IsProjective) (c₀).pb (G₀).M.projective
  have cl : IsClosedImmersion (v₀).hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (w₀).pb inferInstance
  refine ⟨sx,px,cl,?_⟩
  change IsProjective (boundarySource M y).π
  have he : (v₀).hom ≫ (Z₀).π = (boundarySource M y).π := (v₀).over
  rw [← he]
  exact IsProjective.comp_isClosedImmersion ..

def Matches (x : I × Unit → ℂ) (a : Form ((Z₀).pt t₀)) : Prop :=
  ∃ k : Set ((G₀).X.pt (G₀).s), IsCompact k ∧ Disjoint k (G₀).bdry ∧
    (descend M y a).SupportedIn k ∧ d (descend M y a) = 0 ∧
    (relRestrictSmooth ℂ (onBoundary M y) (onBoundary_smooth M y)).H i
      (subEquiv ℂ (onBoundary M y) (G₀).bdry (onBoundary_emb M y) (onBoundary_image M y) i
        (readSum M b e y x)) =
      relIntegralClass (onBoundary M y) (onBoundary_smooth M y) i (descend M y a) 0

theorem matches_of (x : I × Unit → ℂ) {a : Form ((Z₀).pt t₀)}
    {k : Set ((Z₀).pt t₀)} (kc : IsCompact k) (dk : Disjoint k (range ((v₀).an t₀)))
    (ak : a.SupportedIn k) (ca : d a = 0)
    (h : (relRestrictSmooth ℂ ((v₀).an t₀) (smoothAtAn _ v₀)).H i
      (pairB t₀ ℂ i v₀ (supportClass M b e y x)) =
      relIntegralClass ((v₀).an t₀) (smoothAtAn _ v₀) i a 0) : Matches M b e y x a := by
  obtain ⟨l,hl,dl,al⟩ := descend_compact M y kc dk ak
  refine ⟨l,hl,dl,al,?_,descend_relative M b e y x dk ak ca h⟩
  unfold descend
  exact (Form.d_pull a).trans (by rw [ca,map_zero])

#print axioms smooth_proj
#print axioms matches_of
#check Geo.Mixed.assembled
end AbsoluteHodge.Bridge.Affine.Pencil
