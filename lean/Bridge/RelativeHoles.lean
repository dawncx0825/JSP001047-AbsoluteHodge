module
public import Bridge.RelativeGood
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems

theorem realize_holes (W : Hall) (s : Finset ℂ) (hz : 0 ∈ s) (hm : -1 ∈ s)
    (hn : 1 ∉ s) (a : ℂ) (ha : a ≠ 0) :
    ∃ (D : Hall) (F : Pass D W) (C : Cage D) (l : ℂ → D.A),
      F.Pointed ∧ Function.Injective D.a ∧ C.aux = 1 ∧ C.cusp ∧ C.large ∧
      (∀ z ∈ s, D.a (l z) = z ∧ l z ∈ C.holes) ∧
      D.a (l a) = a ∧ IsUnit (l a) := by
  classical
  let S := insert 1 s
  let T := S ∪ ((S ×ˢ S).image fun ij => (ij.1 - ij.2)⁻¹) ∪ {a,a⁻¹}
  obtain ⟨D,F,pt,faith,c⟩ := Disk.generic_pass W (fun z : ↥T => z.val)
  let l := Function.invFun D.a
  have val (z : ℂ) (h : z ∈ T) : D.a (l z) = z := Function.invFun_eq (c ⟨z,h⟩)
  have lift (z) (h : z ∈ s) : D.a (l z) = z := val z (by simp [T,S,h])
  have unit (u v : D.A) (i : D.a u ∈ S) (j : D.a v ∈ S) (ne : u ≠ v) : IsUnit (u-v) := by
    have inv := val (D.a u - D.a v)⁻¹ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(D.a u,D.a v),Finset.mem_product.mpr ⟨i,j⟩,rfl⟩)))
    exact IsUnit.of_mul_eq_one (l (D.a u - D.a v)⁻¹) (faith (by
      rw [map_mul,map_sub,map_one,inv,mul_inv_cancel₀ (sub_ne_zero.mpr (fun h => ne (faith h)))]))
  let B := s.image l
  have mem (i) (hi : i ∈ B) : D.a i ∈ s := by
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp hi
    rwa [lift z h]
  have clear : ∀ i ∈ B, IsUnit (1-i) := by
    intro i hi
    have mi := mem i hi
    refine unit _ _ (by simp [S]) (Finset.mem_insert_of_mem mi) ?_
    rintro rfl
    exact hn (by simpa using mi)
  let C : Cage D := ⟨B,1,fun i hi j hj => unit i j
    (Finset.mem_insert_of_mem (mem i hi)) (Finset.mem_insert_of_mem (mem j hj)),clear⟩
  have z : 0 ∈ B := Finset.mem_image.mpr ⟨0,hz,faith (by rw [map_zero,lift _ hz])⟩
  have va := val a (by simp [T])
  refine ⟨D,F,C,l,pt,faith,rfl,z,Finset.one_lt_card.mpr
    ⟨0,z,l (-1),Finset.mem_image_of_mem l hm,?_⟩,
    fun t h => ⟨lift t h,Finset.mem_image_of_mem l h⟩,va,?_⟩
  · intro e
    have ee := congrArg D.a e
    rw [map_zero,lift _ hm] at ee
    norm_num at ee
  · exact IsUnit.of_mul_eq_one (l a⁻¹) (faith (by
      rw [map_mul,map_one,va,val _ (by simp [T]),mul_inv_cancel₀ ha]))

#print axioms realize_holes
end AbsoluteHodge.Bridge.Affine.Pencil
