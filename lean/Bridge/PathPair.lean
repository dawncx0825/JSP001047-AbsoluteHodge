module
public import Bridge.PathTrace
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 2100000
attribute [local instance] AnRegular.assembled Poincare.assembled StiffGeometry.assembled

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : AffineCompactification W.A) (b : Marking W I (Cell.single M.U) M.d)
local notation "D₀" => overMark M W.zero

open Cell
variable (q : C(↑unitInterval,W.Mark))
local notation "p₀" => basepath q

theorem basis_flat (j : I) :
    ∃ u : cohom ℚ (track (p₀) M.U) M.d, ∀ t,
      pullH ℚ (atTime (p₀) M.U t) M.d u = classes M b (q t) j := by
  obtain ⟨w,hw⟩ := b.flat q j
  refine ⟨singleS (SFT.anProbe (p₀)) ℚ M.d M.U w, fun t => ?_⟩
  have e : singleB ((p₀) t) ℚ M.d M.U ((single M.U).evB ℚ M.d (p₀) t rfl w) =
      pullH ℚ (atTime (p₀) M.U t) M.d (singleS (SFT.anProbe (p₀)) ℚ M.d M.U w) :=
    singleS_natS (SFT.anFunctor ((p₀) t)) ℚ _ w
  rw [← e,hw t]
  rfl

variable {S : Set (track (basepath q) M.bar)} (d : range (run (basepath q) (overMark M W.zero).bdryAlg) ⊆ S)
    (op : IsOpen S) (u : subH ℚ S M.d)

def readPath (t : unitInterval) : subH ℚ (overMark M (q t)).bdry M.d :=
  ((overMark M (q t)).bdryHomeo.pull ℚ M.d).symm
    (takePair (p₀) (D₀).bdryAlg t M.d (fromSub ℚ _ d M.d u))

include op in
theorem pair_path (j : I) :
    ∃ w, ∀ t, trOn M q t w =
      (overMark M (q t)).middle_dual ℚ rfl (readPath M q d u t) (classes M b (q t) j) := by
  obtain ⟨a,ha⟩ := basis_flat M b q j
  have h : (M.d:ℤ) + M.d = 2 * M.d := by omega
  have hs := near_bdry (p₀) (D₀) d op
  refine ⟨fromSub ℚ _ d _ (hs.cup h a u),fun t => ?_⟩
  let F := overMark M (q t)
  have P := (marked_open_pair M).compactPair F.s
  have e := P.dualPair_shrink h F.open_pair F.bdryRep rfl (.id _) rfl
    (fun _ => .id) (classes M b (q t) j) (readPath M q d u t)
  rw [pullH_id] at e
  refine Eq.trans ?_ e
  change trAt M (q t) (relPullH ℚ _ _ _ _ _ _ _) = dualPair _ _ _ _ _
    (F.bdryHomeo.pull ℚ _ (readPath M q d u t))
  rw [readPath,LinearEquiv.apply_symm_apply,
    eval_cup P.toSupportPair d hs (atTime (p₀) M.bar t) (atTime (p₀) _ t)
      rfl (atTime (p₀) M.U t) rfl,ha t]
  rfl

include op in
theorem transport {s t : unitInterval} {c : ℚ}
    (trace : ∀ w, trOn M q t w = c * trOn M q s w)
    {v : I → ℚ} (source : readPath M q d u s = coordinates M b rfl (q s) v) :
    readPath M q d u t = c • coordinates M b rfl (q t) v := by
  apply ((overMark M (q t)).middle_dual ℚ rfl).injective
  apply (classes M b (q t)).ext
  intro j
  obtain ⟨w,h⟩ := pair_path M b q d op u j
  rw [← h t,trace w,h s,source,map_smul,LinearMap.smul_apply,smul_eq_mul,
    read_coordinate,read_coordinate]

#print axioms basis_flat
#print axioms pair_path
#print axioms transport
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
