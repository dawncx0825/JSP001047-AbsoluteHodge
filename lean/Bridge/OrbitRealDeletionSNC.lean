module
public import Bridge.OrbitRealDeletionComp

/-! Endpoint-degree injectivity of restriction to the complement of
an SNC boundary. The open factorization and the induction on labels
are adapted from Geo.Affine.WLBoundaryProof, with Weak Lefschetz used
only on the faces of the boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti WeakLefschetz
variable {K : Type} [Field K] {X U : SchFT K}

private lemma split (u : U ⟶ X) [IsOpenImmersion u.hom]
    {J : X.X.IdealSheafData} (V : X.X.Opens)
    (h : ∀ x, x ∈ range u.hom ↔ x ∈ V ∧ x ∉ J.support) :
    ∃ (Y : SchFT K) (a : Y ⟶ X) (b : U ⟶ Y), IsOpenImmersion a.hom ∧
      range a.hom = V ∧ TruePair (Y.closedImm (J.comap a.hom)) b ∧ b ≫ a = u := by
  let a := X.openImm V
  let b := u.openLift V (fun x _ => ((h _).mp ⟨x,rfl⟩).1)
  have e : b ≫ a = u := u.openLift_imm ..
  have e' : b.hom ≫ a.hom = u.hom := by rw [← comp_hom,e]
  have ha : range a.hom = V := V.range_ι
  refine ⟨_, a, b, inferInstance, ha, ⟨inferInstance, ?_, ?_⟩, e⟩
  · have : IsOpenImmersion (b.hom ≫ a.hom) := by rw [e']; infer_instance
    exact IsOpenImmersion.of_comp b.hom a.hom
  · rw [closedImm_hom, range_subschemeι, support_comap]
    ext y
    change y ∈ range b.hom ↔ a.hom y ∉ J.support
    have t : y ∈ range b.hom ↔ a.hom y ∈ range (b.hom ≫ a.hom) :=
      exists_congr (fun z => Subtype.val_injective.eq_iff.symm)
    rw [t, e', h]
    exact and_iff_right y.2

private lemma affine_comap (u : U ⟶ X) [IsAffineHom u.hom]
    {I : X.X.IdealSheafData} (ha : IsAffineOpen I.support.compl) :
    IsAffineOpen (I.comap u.hom).support.compl := by
  rw [support_comap]
  exact ha.preimage _

theorem injects_boundary [Purity] [AnRegular] (wl : Boundary)
    (s : K →+* ℂ) [IsProper X.π] {ι : Type} {D : ι → X.X.IdealSheafData}
    (h : X.π.SNC D) (i : ι) (ha : IsAffineOpen (D i).support.compl)
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d)
    (u : U ⟶ X) [IsOpenImmersion u.hom]
    (hu : ∀ x, x ∈ range u.hom ↔ ∀ j ≠ i, x ∉ (D j).support)
    (n : ℤ) (hn : n+1 ≤ d) : Injects (Sp.pt s) n (D i) u := by
  induction ι using (measure Nat.card).wf.induction generalizing U with
  | _ ι ih =>
    by_cases hex : ∃ j : ι, j ≠ i
    case neg =>
      have : IsIso u.hom :=
        (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,
          ⟨fun x => (hu x).mpr fun j hj => (hex ⟨j,hj⟩).elim⟩⟩
      exact Injects.iso u
    obtain ⟨j,hj⟩ := hex
    have := h.finite
    let κ := {k : ι // k ≠ j}
    let l : κ := ⟨i,hj.symm⟩
    have lt : Nat.card κ < Nat.card ι := by
      classical
      let := Fintype.ofFinite ι
      let := Fintype.ofFinite κ
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem _ Subtype.val_injective
        (b := j) (fun ⟨k,hk⟩ => k.2 hk)
    -- Reinsert label j to factor U ↪ Y ↪ X.
    let V : X.X.Opens :=
      ⟨⋂ k : κ, ⋂ (_ : k ≠ l), ((D k.val).support : Set X.X)ᶜ,
        isOpen_iInter_of_finite (fun _ => isOpen_iInter_of_finite
          (fun _ => (D _).support.isClosed.isOpen_compl))⟩
    have hV (x) : x ∈ V ↔ ∀ k : κ, k ≠ l → x ∉ (D k.val).support :=
      mem_iInter₂
    have hu' (x) : x ∈ range u.hom ↔ x ∈ V ∧ x ∉ (D j).support := by
      rw [hu,hV]
      refine ⟨fun e => ⟨fun k hk => e k.val (fun t => hk (Subtype.ext t)), e j hj⟩,
        fun ⟨e,t⟩ k hk => ?_⟩
      by_cases hkj : k = j
      · subst k
        exact t
      · exact e ⟨k,hkj⟩ (fun h => hk (congrArg Subtype.val h))
    obtain ⟨Y,a,b,op,r,p,w⟩ := split u V hu'
    rw [← w]
    apply Injects.comp
    · exact ih κ lt (h.restrict Subtype.val_injective) l ha a
        (fun x => (Set.ext_iff.mp r x).trans (hV x))
    · apply delete (a.snc_comap h) hj p
      let c := a.closedSub _ (D j) le_rfl
      have sq := a.isPullback_closedSub (D j)
      have : IsProper (X.closedSub (D j)).π := by rw [← (X.closedImm (D j)).over]; infer_instance
      have : IsOpenImmersion c.hom := MorphismProperty.of_isPullback sq.flip op
      rw [← comap_comp, ← sq.w, comap_comp]
      refine wl s (snc_closedSub h j) l (affine_comap _ ha) (d-1)
        (pureDim_closedSub h j hd) c ?_ (n-1) (by omega)
      intro x
      rw [range_cart_sq sq, r]
      simp only [support_comap]
      exact hV _

end AbsoluteHodge.Bridge.Disk.Ambient
