module
public import Bridge.ObsBranch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pins

/-! A basis generating the integral image in a rational Betti slice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo
open Module AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic

variable {S : Type} [TopologicalSpace S] (n : ℤ)

def rationalPart : Sing.Betti S ℚ →ₗ[ℚ] (Sing.Betti S ℚ).slice n where
  toFun x := ⟨(Sing.Betti S ℚ).part n x, DG.mem_slice.mpr ((Sing.Betti S ℚ).deg_part n x)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext ((Sing.Betti S ℚ).part_smul n a x)

def intPart : Sing.Betti S ℤ →+ (Sing.Betti S ℚ).slice n :=
  (rationalPart n).toAddMonoidHom.comp
    (bCoeff S (Int.castRingHom ℚ).toAddMonoidHom).toAddMonoidHom

theorem intPart_top (h : Sing.FiniteType S) :
    Submodule.span ℚ (Set.range (intPart (S := S) n)) = ⊤ := by
  let f := rationalPart (S := S) n
  let g := (bCoeff S (Int.castRingHom ℚ).toAddMonoidHom).toAddMonoidHom
  have h1 : Submodule.span ℚ (Set.range g) = ⊤ :=
    (h.qbc_ring (algebraMap ℤ ℚ) (RingHom.flat_algebraMap_iff.mpr inferInstance)).bc.span
  have hs : Function.Surjective f := fun x => ⟨x.val,Subtype.ext ((DG.mem_slice.mp x.property).eq)⟩
  change Submodule.span ℚ (Set.range (f ∘ g)) = ⊤
  rw [Set.range_comp,← Submodule.map_span,h1,Submodule.map_top,LinearMap.range_eq_top.mpr hs]

theorem int_basis (h : Sing.FiniteType S) :
    ∃ (ι : Type) (_ : Fintype ι) (B : Basis ι ℚ ((Sing.Betti S ℚ).slice n)),
      (∀ i, ∃ x : Sing.Betti S ℤ, intPart n x = B i) ∧
      ∀ x : Sing.Betti S ℤ, ∃ c : ι → ℤ, intPart n x = ∑ i, c i • B i := by
  classical
  have := h.finite_self ℤ
  let f := intPart (S := S) n
  obtain ⟨ι,fi,p,hi,hz⟩ := AntiBasis.choose_pins f
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range (f ∘ p)) := by
    rw [← intPart_top n h]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := hz x
    change f x ∈ _
    rw [hc]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  let B := Basis.mk hi hs
  have he (i) : B i = f (p i) := Basis.mk_apply _ _ _
  refine ⟨ι,fi,B,fun i => ⟨p i,(he i).symm⟩,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hz x
  exact ⟨c,by simp only [he]; exact hc⟩

end AbsoluteHodge.Bridge.ObsGeom
