module
public import Bridge.PathPair
public import Bridge.PathPatch

/-! The zero section along a path gives a relative probe. Transport of
this probe identifies the actual patch classes at the two endpoints. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Scheme.pt
set_option maxHeartbeats 1500000
attribute [local instance] AnRegular.assembled Poincare.assembled StiffGeometry.assembled

variable {W : Hall} {M : AffineCompactification W.A}

theorem near_closed {Y : SchFT W.A} [IsProjective Y.π]
    {B : Set Y.X} (closed : IsClosed B) {U : Set (Y.X.pt ℂ)} (op : IsOpen U)
    {x : W.Mark} (h : ∀ v : Y.anSet (W.seat (W.loc x)) B, v.val.val ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ v : Y.anSet (W.seat (W.loc y)) B, v.val.val ∈ U := by
  have := IsProjective.isProper Y.π
  let C := {z : Y.X.pt ℂ | z.support ∈ B ∧ z ∉ U}
  have hc : IsClosed C := (closed.preimage continuous_support).inter op.isClosed_compl
  have hp : W.seat (W.loc x) ∈ (Y.π.pt '' C)ᶜ := by
    rintro ⟨z,⟨hz,hn⟩,e⟩
    exact hn (h ⟨⟨z,e⟩,hz⟩)
  have map := (Y.π.isProperMap_pt.isClosedMap C hc).isOpen_compl
  filter_upwards [((W.seat.comp W.loc).continuous.tendsto x).eventually
    (map.eventually_mem hp)] with y hy v
  exact by_contra fun hn => hy ⟨v.val.val,⟨v.property,hn⟩,v.val.property⟩

namespace Patch
variable (T : Patch M)
local notation "D₀" => overMark M W.zero

theorem near {x : W.Mark} (h : T.At x) : ∀ᶠ y in 𝓝 x, T.At y := by
  have := projective M
  have op : IsOpen (Subtype.val '' T.E) := T.op.isOpenEmbedding_subtypeVal.isOpenMap _ T.oe
  filter_upwards [near_closed (Y := ambient M) (x := x) (D₀).bigOpen.isOpen.isClosed_compl T.op h.sub,
    near_closed (Y := ambient M) (x := x) (D₀).away.isOpen.isClosed_compl op h.edge] with y a b
  exact ⟨a,b⟩

variable (q : C(↑unitInterval,W.Mark)) (h : ∀ t, T.At (q t))
local notation "p₀" => basepath q

def across : C(track (p₀) M.bar,T.U) :=
  ⟨fun z => T.zero (h z.val.2) ⟨z.val.1,z.property⟩,
    by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      have e : Continuous fun z : track (p₀) M.bar => z.val.1 :=
        continuous_fst.comp continuous_subtype_val
      exact (D₀).atZero.hom.continuous_pt.comp e⟩

theorem across_mem :
    range (run (p₀) (D₀).bdryAlg) ⊆ (T.across q h) ⁻¹' T.E := by
  rintro _ ⟨z,rfl⟩
  let F := overMark M (q z.val.2)
  exact (T.mark (h z.val.2) (F.bdryRep ⟨z.val.1,z.property⟩)).property

def onProbe : subH ℚ ((T.across q h) ⁻¹' T.E) M.d :=
  subPull ℚ (T.across q h) (mapsTo_preimage _ _) M.d T.y

theorem probe_read (t : unitInterval) :
    readPath M q (T.across_mem q h) (T.onProbe q h) t = T.read (h t) := by
  apply ((overMark M (q t)).bdryHomeo.pull ℚ M.d).injective
  rw [readPath,LinearEquiv.apply_symm_apply,T.read_eq]
  simp only [onProbe,takePair,fromSub,subPull_def,RelHomeo.pull_apply]
  erw [relPullH_comp_apply,relPullH_comp_apply,relPullH_comp_apply]
  all_goals rfl

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : Marking W I (Cell.single M.U) M.d)

theorem carry {s t : unitInterval} {c : ℚ} (trace : ∀ w, trOn M q t w = c * trOn M q s w)
    {v : I → ℚ} (source : T.read (h s) = coordinates M b rfl (q s) v) :
    T.read (h t) = c • coordinates M b rfl (q t) v := by
  rw [← T.probe_read q h t]
  exact transport M b q (T.across_mem q h) (T.oe.preimage (T.across q h).continuous)
    (T.onProbe q h) trace ((T.probe_read q h s).trans source)

#print axioms near
#print axioms carry
end Patch
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
