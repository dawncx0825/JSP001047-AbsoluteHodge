module
public import Bridge.PointedBetti
public import Bridge.OrbitRealShoreBlock
public import Bridge.CuspSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Choose the ramified pencil and the two tangential limits, retaining
the actual inertia-fixed injection at the distinguished point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux
variable [Digit]
attribute [local instance] Analytic.Connectivity.assembled AnalyticMoves.assembled AnRegular.assembled
set_option maxHeartbeats 2000000

structure PencilData {d : ℕ} (F : Front d) (H : Hall) where
  O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d
  P : O.D.Platform H
  Y : Output O P
  aux : P.C.aux = 1
  N : Nearby.Extension F.special F.pad.r
  T : P.C.TangentialMarking
  A : HodgeSystem Digit.val H (Fin Y.det.n)
  tune : T.Tuning 0 Y.det.V A
  block : ∃ U, T.Block Y.source.V U
  S : CuspMap Y N T
  p : Thin P.C S.ε
  atZero : p.val.1 = H.zero

theorem pencil_over_constants
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A) (L : IntermediateField ℚ ℂ),
      FiniteDimensional ℚ L ∧ ∀ H : Hall, L ≤ H.E → Nonempty (PencilData F H) := by
  let := Resolution.assembled
  let := Poincare.assembled
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := projective_glow
  let := GriffithsVariation.holds
  obtain ⟨F,e,O,c,r,L,_,_,_,_,hL,go⟩ :=
    realize_unipotent WeakLefschetz.Compact.assembled A hd dim
  obtain ⟨N⟩ := extend_special F
  refine ⟨F,e,L,hL,fun H le => ?_⟩
  obtain ⟨P,Y,aux,_,all⟩ := go H le
  obtain ⟨T⟩ := P.C.exists_shaft P.cusp
  obtain ⟨h,k,sp⟩ := all T
  obtain ⟨S⟩ := sp N
  obtain ⟨U,tu⟩ := Shore.tune T Y.det.variation h
  obtain ⟨z,hz⟩ := sector_nonempty (lt_min (P.C.r_pos T.cusp (H.loc H.zero)) S.pos)
  exact ⟨O,P,Y,aux,N,T,U,tu,Shore.source_block Y.source T aux k,S,
    ⟨(H.zero,z),lt_min_iff.mp hz⟩,rfl⟩

#print axioms pencil_over_constants
end AbsoluteHodge.Bridge.Disk.Layers.Front
