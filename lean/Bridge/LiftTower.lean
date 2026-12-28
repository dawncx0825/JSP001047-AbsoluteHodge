module
public import Bridge.SpreadConstant
public import OAI.NumberTheory.Transcendence.Fields.Core

/-! Reduce arbitrary finite transcendence degree to a relative curve step.
The class and initial embedding are kept fixed throughout the descent. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal IntermediateField
open OAI.NumberTheory.Transcendence
attribute [local instance 2000] IntermediateField.algebra'

theorem curve_subfield (F K : Type) [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {n : ℕ} (hd : Algebra.trdeg F K = (n : Cardinal) + 1) :
    ∃ k : IntermediateField F K, IsAlgClosed k ∧
      Algebra.trdeg F k = (n : Cardinal) ∧ Algebra.trdeg k K = 1 := by
  have ht : #(Fin n) ≤ (⊥ : IntermediateField F K).relDegree ⊤ := by
    rw [mk_fin,relDegree_top]
    have e : Algebra.trdeg (⊥ : IntermediateField F K) K = Algebra.trdeg F K := by
      have he := trdeg_add_eq F (↥(⊥ : IntermediateField F K)) (A := K)
      rwa [← bot_relDegree,relDegree_self,zero_add] at he
    rw [e,hd]
    exact self_le_add_right _ _
  obtain ⟨a,ha,_⟩ := le_relDegree_iff.mp ht
  let k := (IntermediateField.adjoin F (Set.range a)).acl
  have hk : Algebra.trdeg F k = (n : Cardinal) := by
    rw [← bot_relDegree,relDegree_acl,bot_relDegree,trdeg_adjoin_of_ai (ai_bot.mp ha),mk_fin]
  refine ⟨k,inferInstance,hk,?_⟩
  have he := trdeg_add_eq F (↥k) (A := K)
  rw [hk,hd,add_comm,add_comm (n : Cardinal)] at he
  exact ((add_le_add_iff_of_lt_aleph0 natCast_lt_aleph0).mp he.le).antisymm
    ((add_le_add_iff_of_lt_aleph0 natCast_lt_aleph0).mp he.ge)

def CurveLifts : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℚ K]
    (k : IntermediateField ℚ K) [IsAlgClosed k],
    Algebra.trdeg ℚ k < ℵ₀ → Algebra.trdeg k K = 1 →
    ∀ (Y : SchFT K), Smooth Y.π → IsProjective Y.π →
    ∀ (p : ℕ) (i : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2*(p:ℤ)) i), Hodge Y p i v →
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map k.val.toRingHom)
      (w : Betti (Cell.single X) (2*(p:ℤ)) (i.comp k.val)),
      Hodge X p (i.comp k.val) w ∧
      restrictB (u := k.val) (Cell.Along.single _ g hg) p i w = v

theorem hasLifts_of_curves (hc : CurveLifts) : HasLifts := by
  intro K _ _ _ _ hd
  obtain ⟨n,hn⟩ := lt_aleph0.mp hd
  clear hd
  induction n generalizing K with
  | zero =>
    rw [Nat.cast_zero] at hn
    intro Y hs hp p i v hv
    obtain ⟨X,hX,hP,u,g,hg,h⟩ := lift_trdeg_zero hn Y hs hp
    exact ⟨X,hX,hP,u,g,hg,h p i v hv⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨k,hk,hr,hd⟩ := curve_subfield ℚ K hn
    intro Y hs hp p i v hv
    obtain ⟨X,hX,hP,g,hg,w,hw,rfl⟩ :=
      hc K k (hr.trans_lt natCast_lt_aleph0) hd Y hs hp p i v hv
    obtain ⟨Z,hZ,hQ,u,f,hf,z,hz,rfl⟩ := ih (↥k) hr X hX hP p (i.comp k.val) w hw
    have sq : Sp.map k.val.toRingHom ≫ Sp.map u.toRingHom =
        Sp.map (k.val.comp u).toRingHom := by rw [← Sp.map_comp]; rfl
    refine ⟨Z,hZ,hQ,k.val.comp u,g ≫ f,?_,z,hz,?_⟩
    · rw [Category.assoc,hf,← Category.assoc,hg,Category.assoc,sq]
    · have h := Cell.Along.pullB_comp' ℚ (2*(p:ℤ))
        (Geo.hol_pt_comp (show i.toRingHom.comp k.val.toRingHom = (i.comp k.val).toRingHom from rfl))
        (Geo.hol_pt_comp (show (i.comp k.val).toRingHom.comp u.toRingHom =
          ((i.comp k.val).comp u).toRingHom from rfl)) _ sq
        (Cell.Along.single _ g hg) (Cell.Along.single _ f hf) z
      rw [Cell.Along.single_comp'] at h
      exact h

end AbsoluteHodge.Bridge
