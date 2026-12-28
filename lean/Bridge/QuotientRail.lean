module
public import Bridge.QuotientArrow
public import Bridge.KernelQuotient
/-! Purely Betti recognition of ambient classes from a rational algebraic arrow. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open scoped Kronecker
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {F : Farm} {G : TameFamily F} {W : Hall}

theorem twist_image {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix J I ℚ) (v : J × Unit → ℚ) :
    v ∈ (A ⊗ₖ (1 : Matrix Unit Unit ℚ)).mulVecLin.range ↔
      (fun j => v (j,())) ∈ A.mulVecLin.range := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨fun i => u (i,()),?_⟩
    ext
    simp [mulVec,dotProduct,Fintype.sum_prod_type]
  · rintro ⟨u,hu⟩
    refine ⟨fun i => u i.1,?_⟩
    funext ⟨j,⟨⟩⟩
    simpa [mulVec,dotProduct,Fintype.sum_prod_type] using congrFun hu j



variable {S : Type} [TopologicalSpace S] {g : C(S,G.good)} {l : C(S,W.Pt)}
    {K : Cube (Fin F.n) ⥤ SchFT W.A} (M : G.Frame K) (b : ∀ s, M.g (W.seat (l s)) = g s)
    {t : S} {z : W.Mark} (e : W.loc z = l t)
    {J : Type} [Fintype J] (m : Marking W J (single M.main) F.r)


variable [DecidableEq J] {p : ℕ} [Fact p.Prime] {R : HodgeSystem p W J}
    [Resolution] [BettiMarkingLaws] [MarkedGeneratorLaws]

theorem ambient_rail (hm : m.DefinesRail R) :
    ∃ n : ℕ, ∃ A : HodgeSystem p W (Fin n), ∃ f : A.Map R, ∀ v,
      v ∈ f.β.mulVecLin.range ↔ ∃ w, pullH ℚ (subVal (G.Y (g t))) F.r w =
        (tame M.slice b).decode m e v := by
  have hx := compatible_host G W
  obtain ⟨n,k,_⟩ := BettiMarkingLaws.lattice W (BettiMarkingLaws.solid hx) F.r
  obtain ⟨A,hA,_⟩ := MarkedGeneratorLaws.rail p hx k
  obtain ⟨f,hf⟩ := MarkedGeneratorLaws.rail_map hx (sliced M.slice) hA hm (singleMap (host_arrow M))
  refine ⟨n,A,f,fun v => ?_⟩
  rw [host_image]
  have he (u : Fin n → ℚ) :
      pullB (W.seat (W.loc z)) ℚ F.r (singleMap (host_arrow M)) ((k.b z).equivFun.symm u) =
      (m.b z).equivFun.symm (f.β *ᵥ u) := by
    rw [Module.Basis.equivFun_symm_apply,map_sum,Module.Basis.equivFun_symm_apply]
    simp only [map_smul]
    exact (hf z).mulVec u
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,he u⟩
  · rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := (k.b z).equivFun.symm.surjective x
    exact ⟨u,(m.b z).equivFun.symm.injective ((he u).symm.trans hx)⟩

end AbsoluteHodge.Bridge.Disk.Projection
