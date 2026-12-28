module
public import Bridge.RelativeNormalize
public import Bridge.OrbitRealArcOpen
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! A cofinite restriction of the parameter line retains the original loops. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]
open Analytic Topology

theorem retain_loops {E S : Set ℂ} (openE : IsOpen E) [PathConnectedSpace E]
    (sub : S ⊆ E) (fin : Sᶜ.Finite) (one : 1 ∈ S)
    {Y : Type} [TopologicalSpace Y] (g : C(E,Y))
    {x : Y} {m : ℕ} {γ : Fin m → πpath x x} (cap : Captures g γ) :
    PathConnectedSpace S ∧ Captures (g.comp (.inclusion sub)) γ := by
  have dim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have h := Set.Countable.isPathConnected_compl_of_one_lt_rank dim fin.countable
  rw [compl_compl] at h
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp h,cap.comp _ (fun a => ?_)⟩
  let t : S := ⟨1,one⟩
  refine ⟨t,⟨.mk (PathConnectedSpace.somePath _ _)⟩,?_⟩
  have hd := pureDim_complex.subtype openE
  have := hd.cManifold
  refine (paths_removal (fun z => by rw [(hd z).cdim_eq]; decide) (.inclusion sub)
    (IsInducing.of_comp_iff .subtypeVal |>.mp .subtypeVal) ?_).2.2 t t
  exact (fin.countable.preimage Subtype.val_injective).mono
    (fun z hz => fun i => hz ⟨⟨z,i⟩,rfl⟩)

#print axioms retain_loops
end AbsoluteHodge.Bridge.Affine.Pencil
