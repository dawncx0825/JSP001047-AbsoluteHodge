module
public import Bridge.TateKummer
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

theorem gm_piece : Piece (Gm K) 1 (line N (-1)) := by
  let := Resolution.assembled
  let := ArchTateTheory.assembled
  let := FrameMixed.assembled
  let := Cell.HBFinite.assembled
  let := Cell.Frames.Existence.assemblyStep
  have h : Compatible (single (Gm K)) := by
    obtain ⟨U,e,_⟩ := SnPair.compactify_affine (Gm K)
    rw [← e]
    exact Compatible.single U
  refine at_point h (Gm.hbBasis ((N).seat ((N).loc o)) ℚ) ?_ gm_action
  intro T hf
  let f : K →+* ℂ := ((N).loc o).toRingHom
  have here : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = (N).seat ((N).loc o) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  rw [FitsMHS.frames hf (Gm.isCart_along f) here (Gm.frames (RingHom.id ℂ))
    (fun j => by rw [Gm.frames_b]; exact Gm.along_hbBasis f here ℚ j),
    gm_frames_mhs, neg_neg]

theorem gm_dimension (K : IntermediateField ℚ ℂ) :
    ∃ d : ℕ, ∀ y, (Gm K).π.rdim y = d := by
  have h : ConnectedSpace (Gm K).X :=
    inferInstanceAs (ConnectedSpace (Sp (LaurentPolynomial K)))
  obtain ⟨x⟩ := h.toNonempty
  exact ⟨(Gm K).π.rdim x, fun y =>
    (Gm K).π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace y x⟩

#print axioms gm_piece
#print axioms gm_dimension
end AbsoluteHodge.Bridge.RankTest.Tate
