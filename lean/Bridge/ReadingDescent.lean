module
public import Bridge.ReadingTransport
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

abbrev onBoundary := ((c₀).an l₀).comp ((v₀).an t₀)

theorem onBoundary_image : range (onBoundary M y) = (G₀).bdry :=
  (transport_range w₀ l₀).trans (G₀).bdry_image

theorem onBoundary_emb : IsEmbedding (onBoundary M y) :=
  transport_emb w₀ l₀

theorem onBoundary_smooth (z) : SmoothAt (onBoundary M y) z :=
  transport_smooth w₀ l₀ z

def descend (a : Form (((G₀).X.baseChange g₀).pt t₀)) :=
  pullGlobal (returnMap c₀ l₀) (fun z => (return_hol c₀ l₀ z).smoothAt) a

theorem descend_compact {a : Form (((G₀).X.baseChange g₀).pt t₀)}
    {k : Set (((G₀).X.baseChange g₀).pt t₀)} (hc : IsCompact k)
    (dis : Disjoint k (range ((v₀).an t₀))) (ha : a.SupportedIn k) :
    ∃ l, IsCompact l ∧ Disjoint l (G₀).bdry ∧ (descend M y a).SupportedIn l := by
  refine ⟨_,hc.image ((c₀).an l₀).continuous,?_,return_support l₀ ha⟩
  rw [← onBoundary_image M y]
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ ⟨v,hv⟩
  exact disjoint_left.mp dis hz ⟨v,((c₀).ptHomeo l₀).injective hv⟩

theorem descend_relative (x : I × Unit → ℂ)
    {a : Form (((G₀).X.baseChange g₀).pt t₀)} {k : Set (((G₀).X.baseChange g₀).pt t₀)}
    (dis : Disjoint k (range ((v₀).an t₀))) (ha : a.SupportedIn k) (ca : d a = 0)
    (h : (relRestrictSmooth ℂ ((v₀).an t₀) (smoothAtAn _ v₀)).H i
      (pairB t₀ ℂ i v₀ (supportClass M b e y x)) =
      relIntegralClass ((v₀).an t₀) (smoothAtAn _ v₀) i a 0) :
    (relRestrictSmooth ℂ (onBoundary M y) (onBoundary_smooth M y)).H i
      (subEquiv ℂ (onBoundary M y) (G₀).bdry (onBoundary_emb M y) (onBoundary_image M y) i
        (readSum M b e y x)) =
      relIntegralClass (onBoundary M y) (onBoundary_smooth M y) i (descend M y a) 0 := by
  have zero : pullGlobal ((v₀).an t₀) (smoothAtAn _ v₀) a = 0 := by
    refine Form.ext_of_eqAt fun z _ => pull_global_zero _ ?_
    exact ha _ fun hz => disjoint_left.mp dis hz (mem_range_self z)
  erw [read_cart M b e y x] at h
  exact inverse_period ((w₀).an l₀) (G₀).bdry_image (return_left c₀ l₀) (return_right c₀ l₀)
    (onBoundary_emb M y) (onBoundary_image M y) (onBoundary_smooth M y)
    (fun z => (return_hol c₀ l₀ z).smoothAt) _ ca zero h

#print axioms descend_compact
#print axioms descend_relative
end AbsoluteHodge.Bridge.Affine.Pencil
