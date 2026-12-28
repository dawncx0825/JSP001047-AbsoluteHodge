module
public import Bridge.ReadingLift
public import Bridge.CornerScheme
public import Bridge.SeedMarkedDual

/-! Algebraic lifts of the marked columns. The two relative bases are
related by the actual excision isomorphism. -/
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
local notation "F₀" => overMark M W.zero

theorem marked_open_pair :
    SFT.PDPair (F₀).bdryAlg M.j M.d where
  toTruePair := M.j.truePair_vanishingIdeal
  proper := IsProjective.isProper M.bar.π
  smooth := inferInstance
  dim := (F₀).dim_open

def edgeBasis : Basis I ℚ ((pair (F₀).bdryAlg).HB (F₀).s ℚ i) :=
  (Pi.basisFun ℚ I).map ((coordinates M b e W.zero).trans
    (relB (F₀).s ℚ (F₀).bdryHomeo i))

def centralBasis : Basis I ℚ ((pair (F₀).edgeAlg).HB (F₀).s ℚ i) :=
  (Pi.basisFun ℚ I).map (((coordinates M b e W.zero).trans ((F₀).uncut ℚ i)).trans
    (relB (F₀).s ℚ (F₀).cornerHomeo i))

theorem edge_pair (il : i+i = 2*(M.d:ℤ)) (r t : I) :
    dualPairB (F₀).s ℚ (F₀).bdryAlg M.j M.d il (b.b W.zero r) (edgeBasis M b e t) =
      (1 : Matrix I I ℚ) r t := by
  let u := coordinates M b e W.zero (Pi.single t 1)
  have h := ((marked_open_pair M).compactPair (F₀).s).dualPair_shrink il
    (F₀).open_pair (F₀).bdryRep rfl (.id _) rfl (fun _ => .id)
    (classes M b W.zero r) u
  rw [pullH_id] at h
  rw [dualPairB_apply]
  simp only [edgeBasis,Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply,
    pairB_relB,RelHomeo.pull_apply]
  refine h.trans ?_
  change (F₀).middle_dual ℚ e u (classes M b W.zero r) = _
  unfold u
  rw [read_coordinate]
  simp [Pi.single_apply,Matrix.one_apply]

theorem central_read (t : I) :
    Cell.pullB (F₀).s ℚ i (F₀).cornerCell (centralBasis M b e t) = edgeBasis M b e t := by
  simp only [centralBasis,edgeBasis,Basis.map_apply,LinearEquiv.trans_apply,
    (F₀).corner_cell_read]
  exact congrArg (relB (F₀).s ℚ (F₀).bdryHomeo i)
    ((LinearEquiv.ofBijective _ ((F₀).corner_bijective ℚ i)).apply_symm_apply _)

abbrev centralForget := inCone (singleMap (F₀).edgeAlg)

theorem central_forget (t : I) :
    Cell.pullB (F₀).s ℚ i (centralForget M) (centralBasis M b e t) =
      (singleB (F₀).s ℚ i _).symm (pullH ℚ (F₀).specialRep i
        (columns M b e W.zero (Pi.single t 1))) := by
  apply (singleB (F₀).s ℚ i _).injective
  rw [LinearEquiv.apply_symm_apply,centralForget,← πH_pairB]
  simp only [centralBasis,Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply,
    pairB_relB,RelHomeo.pull_apply,πH_relPullH]
  rfl

theorem to_central [ArtinKit] {p : ℕ} [Fact p.Prime] {N : Matrix I I ℚ_[p]}
    {v : Sp ℂ ⟶ Sp W.A} {x y : (Sp ℂ).pt ℂ} {a : v.pt x = (F₀).s} {c : v.pt y = (F₀).s}
    (h : Carries a c N (edgeBasis M b e)) :
    Carries a c N (fun t => (singleB (F₀).s ℚ i _).symm (pullH ℚ (F₀).specialRep i
        (columns M b e W.zero (Pi.single t 1)))) := by
  have er := funext (central_read M b e)
  have H : Carries a c N (centralBasis M b e) := by
    apply Carries.reflect (F₀).cornerCell (centralBasis M b e).formsBasis
    · rw [er]; exact (edgeBasis M b e).formsBasis
    · rw [er]; exact h
  rw [← funext (central_forget M b e)]
  intro Z l
  exact H.map (centralForget M) l

#print axioms marked_open_pair
#print axioms edge_pair
#print axioms to_central
end AbsoluteHodge.Bridge.Affine.Pencil
