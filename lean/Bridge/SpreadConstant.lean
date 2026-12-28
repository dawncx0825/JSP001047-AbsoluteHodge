module
public import Bridge.Unconditional
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps

/-! For every algebraically closed field of transcendence degree zero the
geometric lifting assertion follows by an isomorphism of ground fields. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal
open OAI.NumberTheory.Transcendence

variable {k K : Type} [Field k] [Field K] [Algebra ℚ k] [Algebra ℚ K]

theorem lift_equiv (r : k ≃ₐ[ℚ] K) (Y : SchFT K)
    (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toAlgHom.toRingHom),
    ∀ (p : ℕ) (i : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2*(p:ℤ)) i), Hodge Y p i v →
    ∃ (w : Betti (Cell.single X) (2*(p:ℤ)) (i.comp r.toAlgHom)),
      Hodge X p (i.comp r.toAlgHom) w ∧
      restrictB (u := r.toAlgHom) (Cell.Along.single _ g hg) p i w = v := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let a := r.toAlgHom.toRingHom
  let b := r.symm.toAlgHom.toRingHom
  have hab : Sp.map a ≫ Sp.map b = 𝟙 (Sp K) := by
    rw [← Sp.map_comp, show a.comp b = RingHom.id K from RingHom.ext r.apply_symm_apply,
      Sp.map_id]
  have hba : Sp.map b ≫ Sp.map a = 𝟙 (Sp k) := by
    rw [← Sp.map_comp, show b.comp a = RingHom.id k from RingHom.ext r.symm_apply_apply,
      Sp.map_id]
  have : IsIso (Sp.map a) := ⟨_,hab,hba⟩
  have : IsSFT (Sp.map a) := {}
  let X : SchFT k := { X := Y.X, π := Y.π ≫ Sp.map a }
  have hX : Smooth X.π := inferInstanceAs (Smooth (Y.π ≫ Sp.map a))
  have hpX : IsProjective X.π := inferInstanceAs (IsProjective (Y.π ≫ Sp.map a))
  let g : Y.X ⟶ X.X := 𝟙 _
  let f : X.X ⟶ Y.X := 𝟙 _
  have hg : g ≫ X.π = Y.π ≫ Sp.map a := Category.id_comp _
  have hf : f ≫ Y.π = X.π ≫ Sp.map b := by
    change 𝟙 _ ≫ Y.π = (Y.π ≫ Sp.map a) ≫ Sp.map b
    rw [Category.assoc, hab, Category.id_comp, Category.comp_id]
  refine ⟨X,hX,hpX,g,hg,fun p i v hv => ?_⟩
  let t := (i.comp r.toAlgHom).toRingHom
  have ht : t.comp b = i.toRingHom := RingHom.ext (fun x => congrArg i (r.apply_symm_apply x))
  let m := 2*(p:ℤ)
  let F := Cell.Along.single (Sp.map b) f hf
  let G := Cell.Along.single (Sp.map a) g hg
  let w := F.pullB ℚ m (Geo.hol_pt_comp ht) v
  refine ⟨w,?_,?_⟩
  · unfold Hodge
    unfold w
    rw [← Cell.coeffB_algebraMap, Cell.Along.coeffB_pullB, Cell.coeffB_algebraMap]
    exact F.pullB_mem_F ht hv
  · have ht' : i.toRingHom.comp a = t := rfl
    change G.pullB ℚ m (Geo.hol_pt_comp ht') (F.pullB ℚ m (Geo.hol_pt_comp ht) v) = v
    rw [← Cell.Along.pullB_comp' ℚ m _ _ _ hab]
    have hid : G.comp' F _ hab = Cell.Along.id (Cell.single Y) := by
      unfold G F
      rw [Cell.Along.single_comp']
      apply Cell.Along.base_injective
      ext i j
      cases i
      cases j
      simp [g,f]
      rfl
    rw [hid, Cell.Along.pullB_id]
    rfl

theorem lift_trdeg_zero [IsAlgClosed K] (h0 : Algebra.trdeg ℚ K = 0)
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (X : SchFT qbar), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (u : qbar →ₐ[ℚ] K) (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map u.toRingHom),
    ∀ (p : ℕ) (i : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2*(p:ℤ)) i), Hodge Y p i v →
    ∃ (w : Betti (Cell.single X) (2*(p:ℤ)) (i.comp u)),
      Hodge X p (i.comp u) w ∧
      restrictB (u := u) (Cell.Along.single _ g hg) p i w = v := by
  have : Algebra.IsAlgebraic ℚ K := trdeg_eq_zero_iff.mp h0
  have : IsAlgClosure ℚ K := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv ℚ qbar K
  obtain ⟨X,hX,hpX,g,hg,h⟩ := lift_equiv e Y hs hp
  exact ⟨X,hX,hpX,e.toAlgHom,g,hg,h⟩

theorem paired_trdeg_zero [IsAlgClosed K] (h0 : Algebra.trdeg ℚ K = 0)
    (h : AlgebraicCase) (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (p : ℕ) (i : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2*(p:ℤ)) i)
    (hv : Hodge Y p i v) : Paired (Cell.single Y) (2*(p:ℤ)) p (Hodge Y p) i v := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : ArtinKit := ArtinKit.assembled
  obtain ⟨X,hX,hpX,u,g,hg,h'⟩ := lift_trdeg_zero h0 Y hs hp
  obtain ⟨w,hw,rfl⟩ := h' p i v hv
  exact paired_restrict (u := u) (Cell.Along.single _ g hg) p (h0.trans_lt aleph0_pos)
    i w hv (h X hX hpX p (i.comp u) w hw)

end AbsoluteHodge.Bridge
