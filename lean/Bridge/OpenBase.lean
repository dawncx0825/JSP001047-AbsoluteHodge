module
public import Bridge.OpenMarked
public import Bridge.OpenArbitrary
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-! Change the base in compactly supported Betti cohomology without
a smoothness condition on the boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Set Topology
set_option maxHeartbeats 1800000

theorem OpenMatch.pull {X Y : Type} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] {i : ℤ} {α : Form Y} {f : C(X,Y)}
    {B : Set X} {D : Set Y} (hf : ∀ z, SmoothAt f z) (m : MapsTo f B D)
    {x : subH ℂ D i} (h : OpenMatch x α) :
    OpenMatch (subPull ℂ f m i x) (pullGlobal f hf α) := by
  obtain ⟨ca,V,op,s,u,rfl,z,r⟩ := h
  let U := f ⁻¹' V
  have t : B ⊆ U := fun _ h => s (m h)
  have k : MapsTo f U V := fun _ h => h
  refine ⟨(d_pull α).trans (by rw [ca,map_zero]),U,op.preimage f.continuous,t,
    subPull ℂ f k i u,?_,fun w hw => pull_global_zero hf (z _ hw),?_⟩
  · exact (subForget_subPull ℂ t f k u).trans (subPull_subForget ℂ f m s u).symm
  have cb : pullGlobal (subVal V) (fun _ => regAt_subtype_val) α = d (0 : Form V) := by
    rw [map_zero]
    exact ext_of_eqAt fun v _ => pull_global_zero (f := subVal V) (fun _ => regAt_subtype_val)
      (y := v) (z _ v.property)
  have hg : ∀ z, SmoothAt (subMap f k) z :=
    fun z => regAt_subtype.mpr ((hf _).comp regAt_subtype_val)
  have e := pull_relative_integral (u := subVal U) (fun _ => regAt_subtype_val) hf hg rfl ca cb r
  rw [map_zero] at e
  exact e

theorem pull_inverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {D : Set Y} {f : C(X,Y)} {g : C(Y,X)}
    (m : MapsTo f B D) (h : MapsTo g D B) (e : f.comp g = .id _)
    {i : ℤ} (x : subH ℂ D i) :
    subPull ℂ g h i (subPull ℂ f m i x) = x := by
  rw [subPull_comp_apply]
  have aux (u : C(Y,Y)) (a : MapsTo u D D) (hu : u = .id _) :
      subPull ℂ u a i x = x := by
    subst u
    rw [subPull_id]
    rfl
  exact aux _ _ e

#print axioms OpenMatch.pull
end AbsoluteHodge.Bridge.Disk.Shore.Compact

namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
open Disk Disk.Shore.Compact Analytic Geo Form
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ)) (y : W.Mark)
set_option quotPrecheck false
local notation "G₀" => overMark M y
local notation "g₀" => Sp.map (W.loc y).toRingHom
local notation "t₀" => Sp.pt (RingHom.id ℂ)
local notation "c₀" => (G₀).X.cart g₀
local notation "l₀" => afterPt (W.loc y).toRingHom
local notation "v₀" => (G₀).bdryAlg.baseChange g₀
local notation "j₀" => (v₀).an t₀
local notation "Z₀" => (G₀).X.baseChange g₀

theorem boundary_forward : MapsTo ((c₀).an l₀) (range (j₀)) (G₀).bdry := by
  rintro _ ⟨z,rfl⟩
  exact (onBoundary_image M y).le (mem_range_self z)

theorem boundary_return : MapsTo (returnMap c₀ l₀) (G₀).bdry (range (j₀)) := by
  intro z hz
  obtain ⟨v,rfl⟩ := (onBoundary_image M y).ge hz
  exact ⟨v,(DFunLike.congr_fun (return_left c₀ l₀) ((j₀) v)).symm⟩

def read_open (x : I × Unit → ℂ) : subH ℂ (range (j₀)) i :=
  subPull ℂ ((c₀).an l₀) (boundary_forward M y) i (readSum M b e y x)

theorem from_read_open (x : I × Unit → ℂ) :
    fromSub ℂ (j₀) (Subset.refl _) i (read_open M b e y x) =
      pairB t₀ ℂ i v₀ (supportClass M b e y x) := by
  erw [read_cart M b e y x]
  exact (relPullH_fromSub (j₀) (Subset.refl _) ((G₀).bdryAlg.an (G₀).s)
    (G₀).bdry_image.le _ _ ((SFT.comm_baseChange (G₀).bdryAlg g₀).an l₀)
    (boundary_forward M y) (readSum M b e y x)).symm

theorem descend_open (x : I × Unit → ℂ) {α : Form ((Z₀).pt t₀)}
    (h : OpenMatch (read_open M b e y x) α) :
    OpenMatch (readSum M b e y x) (descend M y α) := by
  have w := h.pull (fun z => (return_hol c₀ l₀ z).smoothAt) (boundary_return M y)
  exact (congrArg (fun u => OpenMatch u (descend M y α))
    (pull_inverse (boundary_forward M y) (boundary_return M y)
      (return_right c₀ l₀) (readSum M b e y x))).mp w

theorem read_representative (x : I × Unit → ℂ) :
    ∃ α : Form ((Z₀).pt t₀), α.HasDeg i ∧ OpenMatch (read_open M b e y x) α := by
  obtain ⟨sx,px,cl,pd⟩ := smooth_proj M y
  have : CompactSpace ((boundarySource M y).pt t₀) :=
    (boundarySource M y).π.compactSpace_an t₀
  have : CompactSpace ((Z₀).pt t₀) := (Z₀).π.compactSpace_an t₀
  exact arbitrary_open ((Z₀).bettiRegular t₀)
    (((boundarySource M y).bettiRegular t₀).homeomorph ((v₀).isEmbedding_an t₀).toHomeomorph)
    (isCompact_range (j₀).continuous) _

#print axioms from_read_open
#print axioms descend_open
#print axioms read_representative
end AbsoluteHodge.Bridge.Affine.Pencil
