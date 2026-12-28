module
public import Bridge.TateMultiplicative
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Unit
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeBounds
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Frames
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

open Cell Module Matrix MumfordTate Arith.Local
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
local notation "N" => numberPoint K
local notation "o" => Hall.zero (numberPoint K)

open CategoryTheory.MonoidalCategory
open AbsoluteHodge.Bridge Betti

theorem unit_action (m : Marking N Unit (single (SFT.base (Sp K))) 0)
    (A : ArithmeticSystem 2 N Unit)
    (e : m.b o = unitBBasis (show K →+* ℂ from ((N).loc o).toRingHom))
    (ha : m.DefinesArithmeticTransport A)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ ((N).loc o a) = (N).loc o a) :
    A.tr o o ((N).via σ.toRingHom k) =
      scalarPadic Unit ((N).chi 2 ((N).via σ.toRingHom k) ^ (0:ℤ)) := by
  let := BettiMarkingLaws.holds
  let : ArtinKit := ArtinKit.assembled
  let := Geo.Comparison.assembled
  let f : K →+* ℂ := ((N).loc o).toRingHom
  have here : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = (N).seat ((N).loc o) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have there : (Sp.map f).pt (Sp.pt σ.toRingHom) = (N).seat ((N).loc o) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (show σ.toRingHom.comp f = f from RingHom.ext k)
  have hc := Cell.Along.isCart_singleCart (SFT.Cart.base (Sp.map f))
  have t := BettiMarkingLaws.conj ha hc o o σ.toRingHom k here there (fun _ => rfl)
  have li := ((m.b o).formsBasis.map_bc (hc.isBC_etLift 2 0 there)).linearIndependent
  rw [zpow_zero,map_one]
  apply Units.ext
  apply t.unique _ li
  apply (Expresses.one _).congr_left
  intro i
  let V := SFT.base (Sp ℂ)
  simp only [Function.comp_apply,e]
  erw [Cell.Along.etLift_apply,Cell.Along.etLift_apply]
  apply (singleETX (SFT.forget _) 2 0 V).injective
  erw [unitBBasis_apply f i]
  erw [Cell.Along.pullB_unitB,Cell.Along.etLift_apply,Cell.Along.pullB_unitB]
  erw [BET_single_const _ _ V _ (singleB_unitB ..),BET_single_const _ _ V _ (singleB_unitB ..)]

theorem ground : Piece (SFT.base (Sp K)) 0 (line N 0) := by
  let := Resolution.assembled
  let := ArchTateTheory.assembled
  let := Geo.LogComparison.assembled
  let := FrameMixed.assembled
  let := Cell.HBFinite.assembled
  let := Cell.Frames.Existence.assemblyStep
  have h : Compatible (single (SFT.base (Sp K))) := by
    obtain ⟨U,e,_⟩ := SnPair.compactify_affine (SFT.base (Sp K))
    rw [← e]
    exact Compatible.single U
  refine at_point h (unitBBasis (show K →+* ℂ from ((N).loc o).toRingHom)) ?_ unit_action
  intro T hf
  let f : K →+* ℂ := ((N).loc o).toRingHom
  have here : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = (N).seat ((N).loc o) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have hc := Cell.Along.isCart_singleCart (SFT.Cart.base (Sp.map f))
  rw [FitsMHS.frames hf hc here (unitFrames (RingHom.id ℂ))
    (fun j => by rw [unitFrames_b_apply]; erw [unitBBasis_apply f j,Cell.Along.pullB_unitB]),neg_zero]
  refine MHS.eq_step_of_F _ ?_ ?_
  · rw [Frames.mhs_F,Frames.F,F_eq_top _ _ _ le_rfl,Submodule.comap_top]
  · rw [Frames.mhs_F,Frames.F,F_eq_bot_of_lt,Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr (unitFrames _).bijective_B.injective]
    exact fun _ => show (0:ℤ)-0 < 1 from by decide

#print axioms ground
end AbsoluteHodge.Bridge.RankTest.Tate
