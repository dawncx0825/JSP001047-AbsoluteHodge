module
public import Bridge.OrbitRealSliceZero

/-! Complete intersections of an SNC system with affine complements.
At positive dimension the complex fiber is path connected. In dimension
zero it is still nonempty. -/
@[expose] public noncomputable section
set_option maxHeartbeats 950000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti WeakLefschetz

variable {K : Type} [Field K] {X : SchFT K} {ι : Type}
    {D : ι → X.X.IdealSheafData} (s : K →+* ℂ)
    {d : ℕ} [IsProper X.π] [PathConnectedSpace (X.pt (Sp.pt s))]

theorem intersection (wl : Boundary) (sn : X.π.SNC D)
    (aff : ∀ i, IsAffineOpen (D i).support.compl) (dim : ∀ x, X.π.rdim x = d)
    (U : Finset ι) (le : U.card ≤ d) :
    ∃ (Z : SchFT K) (i : Z ⟶ X), IsClosedImmersion i.hom ∧
      i.hom.ker = ⨆ j : U, D j ∧ Smooth Z.π ∧ (∀ z, Z.π.rdim z = d - U.card) ∧
      Nonempty (Z.pt (Sp.pt s)) ∧ (U.card < d → PathConnectedSpace (Z.pt (Sp.pt s))) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨X,𝟙 _,inferInstance,?_,sn.smooth,?_,inferInstance,fun _ => inferInstance⟩
    · simp
    · simpa using dim
  | @insert j U hj ih =>
    rw [Finset.card_insert_of_notMem hj] at le ⊢
    obtain ⟨Z,i,cl,ker,_,dim',_,hp⟩ := ih (by omega)
    have : IsProper Z.π := by rw [← i.over];infer_instance
    have : PathConnectedSpace (Z.pt (Sp.pt s)) := hp (by omega)
    let J := (D j).comap i.hom
    have h : Z.π.SNC (fun _ : Unit => J) := by
      rw [← i.over]
      exact sn.stratum_range (e := fun k : U => k.val) (m := fun _ => j)
        Subtype.val_injective (Function.injective_of_subsingleton _) (fun k _ e =>
          hj (e ▸ k.property)) ker
    have a : IsAffineOpen J.support.compl := by
      unfold J
      rw [support_comap]
      exact (aff j).preimage _
    obtain ⟨hn,hc⟩ := one_cut s wl h a dim' (by omega)
    refine ⟨Z.closedSub J,Z.closedImm J ≫ i,?_,?_,(snc_closedSub h ()).smooth,
      fun z => ?_,hn,fun _ => hc (by omega)⟩
    · rw [comp_hom];infer_instance
    · rw [ker_cut,ker]
      refine le_antisymm (sup_le (iSup_le fun k =>
        le_iSup_of_le ⟨k.val,Finset.mem_insert_of_mem k.property⟩ le_rfl)
        (le_iSup_of_le ⟨j,Finset.mem_insert_self ..⟩ le_rfl)) (iSup_le ?_)
      rintro ⟨k,hk⟩
      rcases Finset.mem_insert.mp hk with rfl|hu
      · exact le_sup_right
      · exact le_sup_of_le_left (le_iSup (fun x : U => D x) ⟨k,hu⟩)
    · exact (pureDim_closedSub h () dim' z).trans (by omega)

theorem complete [Fintype ι] (wl : Boundary) (sn : X.π.SNC D)
    (aff : ∀ i, IsAffineOpen (D i).support.compl) (dim : ∀ x, X.π.rdim x = d)
    (le : Fintype.card ι ≤ d) :
    ∃ (Z : SchFT K) (i : Z ⟶ X), IsClosedImmersion i.hom ∧
      i.hom.ker = ⨆ j, D j ∧ Smooth Z.π ∧ (∀ z, Z.π.rdim z = d - Fintype.card ι) ∧
      Nonempty (Z.pt (Sp.pt s)) ∧ (Fintype.card ι < d → PathConnectedSpace (Z.pt (Sp.pt s))) := by
  have aux := intersection s wl sn aff dim Finset.univ (by simpa using le)
  have eq : (⨆ j : ↥(Finset.univ : Finset ι), D j) = ⨆ j, D j :=
    le_antisymm (iSup_le fun j => le_iSup _ j.val) (iSup_le fun j =>
      le_iSup_of_le ⟨j,Finset.mem_univ _⟩ le_rfl)
  simpa only [eq,Finset.card_univ] using aux

end AbsoluteHodge.Bridge.Disk.Layers
