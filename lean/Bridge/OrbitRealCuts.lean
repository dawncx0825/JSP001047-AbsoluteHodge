module
public import Bridge.OrbitRealSource
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic
import Mathlib.Analysis.Normed.Module.Connected

/-! A rational principal open on the affine line becomes a cage
after adjoining its finite set of roots. No extension of the
coefficient field depends on the eventual Hall. -/
@[expose] public noncomputable section
set_option maxHeartbeats 460000
namespace AbsoluteHodge.Bridge.Disk
open Polynomial OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

structure Cuts (p : ℚ[X]) {H : Hall} (C : Cage H) : Prop where
  aux : C.aux = 1
  cusp : C.cusp
  large : C.large
  free (x : H.Pt) (z : ℂ) : aeval z p ≠ 0 ↔ ∀ i ∈ C.holes, z ≠ x i

theorem punctures {p : ℚ[X]} (n : aeval (1:ℂ) p ≠ 0)
    (hz : aeval (0:ℂ) p = 0) (hm : aeval (-1:ℂ) p = 0) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      ∀ H : Hall, L ≤ H.E → ∃ C : Cage H, Cuts p C := by
  classical
  have hn : p ≠ 0 := fun e => n (by rw [e,map_zero])
  let Z := {z : ℂ | aeval z p = 0}
  have hfin : Z.Finite := by
    simp only [Z,aeval_def,← eval_map]
    exact finite_setOfPred_isRoot (Polynomial.map_ne_zero hn)
  have := hfin.fintype
  let L := IntermediateField.adjoin ℚ Z
  refine ⟨L,IntermediateField.finiteDimensional_adjoin (fun z h =>
    (show IsAlgebraic ℚ z from ⟨p,hn,h⟩).isIntegral),?_⟩
  intro H h
  let c (z : Z) : H.E := ⟨z.val,h (IntermediateField.subset_adjoin ℚ Z z.property)⟩
  let f (z : Z) := algebraMap H.E H.A (c z)
  have val (x : H.Pt) (z : Z) : x (f z) = z.val := x.commutes (c z)
  let B := Finset.univ.image f
  have hu {i j : H.E} (hne : algebraMap H.E H.A i ≠ algebraMap H.E H.A j) :
      IsUnit (algebraMap H.E H.A i - algebraMap H.E H.A j) := by
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => hne (by rw [e])))).map _
  have hs : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → IsUnit (i-j) := by
    simp only [B,Finset.forall_mem_image]
    exact fun _ _ _ _ => hu
  have hc : ∀ i ∈ B, IsUnit (1-i) := by
    simp only [B,Finset.forall_mem_image]
    intro z _
    rw [← map_one (algebraMap H.E H.A)]
    refine hu (fun e => n ?_)
    have he := congrArg H.a e
    rw [map_one,map_one,val] at he
    rw [he]
    exact z.property
  let C : Cage H := ⟨B,1,hs,hc⟩
  have zero : 0 ∈ B := Finset.mem_image.mpr ⟨⟨0,hz⟩,Finset.mem_univ _,by
    change algebraMap H.E H.A 0 = 0
    rw [map_zero]⟩
  refine ⟨C,rfl,zero,?_,fun x z => ?_⟩
  · exact Finset.one_lt_card.mpr ⟨0,zero,f ⟨-1,hm⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _),fun e => by
        have he := congrArg H.a e
        rw [map_zero,val] at he
        norm_num at he⟩
  · change _ ↔ ∀ i ∈ B, z ≠ x i
    constructor
    · intro h a ha e
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      rw [val] at e
      apply h
      rw [e]
      exact u.property
    · intro h e
      exact h (f ⟨z,e⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (val x ⟨z,e⟩).symm

end AbsoluteHodge.Bridge.Disk
