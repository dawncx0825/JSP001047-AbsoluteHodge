module
public import Bridge.OrbitRealPositive
public import Bridge.OrbitRealMember

/-! Construct the measuring Trial with an assigned complete
intersection at its center. The first construction is adapted from
FamTrial.of_seed, retaining the equation in the conclusion. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits SFT Scheme.Hom Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation LineBundle

variable {F : Farm} {σ : Type} [Fintype σ]

theorem keep (R : Seed F σ) : ∃ A : Trial F σ, A.toSeed = R := by
  have : IsSFT (prod.snd : F.X.X ⨯ P σ ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π (P.π σ)) inferInstance
  have reg : ((prod.fst : F.X.X ⨯ P σ ⟶ _).lineMap (bundle R.x)).Reg
      (R.equation prod.fst prod.snd P.s (P.t σ)) :=
    R.reg_eqn _ ((F.X.X ⨯ P σ).regOn_one _)
      (fun j z _ => (P.reg_s j _ trivial).map _ z)
      (fun z _ => (P.reg_t σ _ trivial).map _ z)
  obtain ⟨S,i,hi⟩ := (⟨_, prod.snd ≫ P.π σ⟩ : SchFT ℚ).exists_isHypersurface reg
  refine ⟨⟨R, S, i.hom ≫ prod.fst, i.hom ≫ prod.snd, ?_⟩,rfl⟩
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  exact hi

variable {J : Type} [Fintype J] (T : J → F.X.X.IdealSheafData)

def Contains (A : Trial F σ) (W : J → F.X.X.IdealSheafData) : Prop :=
  ∀ {Z : Scheme.{0}} (z : Z ⟶ F.X.X),
    (∀ i, T i ≤ z.ker ∨ W i ≤ z.ker) → z.rawMap A.g = 0

theorem layered (h : F.X.π.SNC (Sum.elim F.D T))
    (dim : F.r + 1 < 2 * Fintype.card J) :
    ∃ (σ : Type) (_ : Fintype σ) (A : Trial F σ) (D : Ambient.Centered A)
      (W : J → F.X.X.IdealSheafData),
      F.X.π.SNC (Sum.elim (Sum.elim F.D T) W) ∧
      (∀ i, IsAffineOpen (W i).support.compl) ∧ Contains T A W ∧ 0 ∈ D.good := by
  have ht : F.X.π.SNC T := h.restrict (e := Sum.inr) Sum.inr_injective
  choose M t rt et using fun i => (ht.isCartier i).exists_line
  obtain ⟨σ,_,R,am⟩ := positive_seed M
  obtain ⟨w,rw',W,I,ew,sn,reg,ei,hI⟩ := ample h (fun x => (F.dim x).trans_lt dim) et rt am
  let R' : Seed F σ := { R with
    g := ∑ i, t i * w i
    reg_g := reg
    transverse := ⟨I,ei,hI⟩ }
  obtain ⟨A,hA⟩ := keep R'
  obtain ⟨D⟩ := Ambient.centered A
  refine ⟨σ,_,A,D,W,sn,?_,?_,D.zero_mem⟩
  · intro i
    have : IsProper F.X.π := IsProjective.isProper _
    have eq : IsHypersurface (F.X.closedImm (W i)).hom (w i) :=
      ⟨inferInstance,by rw [ker_closedImm]; exact ew i⟩
    rw [← F.X.ker_closedImm (W i),eq.compl]
    exact (am i).isAmple.isAffineOpen F.X.π (rw' i)
  · intro Z z hz
    rw [hA]
    change z.rawMap (∑ i, t i * w i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    rcases hz i with a|a
    · have eq : IsHypersurface (F.X.closedImm (T i)).hom (t i) :=
        ⟨inferInstance,by rw [ker_closedImm]; exact et i⟩
      rw [(eq.le_ker_iff z).mp (by rw [ker_closedImm];exact a),zero_mul]
    · have eq : IsHypersurface (F.X.closedImm (W i)).hom (w i) :=
        ⟨inferInstance,by rw [ker_closedImm]; exact ew i⟩
      rw [(eq.le_ker_iff z).mp (by rw [ker_closedImm];exact a),mul_zero]

end AbsoluteHodge.Bridge.Disk.Layers
