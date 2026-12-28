module
public import Bridge.OrbitRealComplete

/-! Two complementary transverse complete intersections with
nonempty finite intersection. -/
@[expose] public noncomputable section
set_option maxHeartbeats 950000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti WeakLefschetz MumfordTate.M

variable {X Z W P : SchFT ℚ}

theorem factors (i : Z ⟶ X) (p : P ⟶ X) [IsClosedImmersion i.hom]
    (h : i.hom.ker ≤ p.hom.ker) : ∃ u : P ⟶ Z, u ≫ i = p :=
  ⟨⟨IsClosedImmersion.lift i.hom p.hom h,by
    rw [← i.over,IsClosedImmersion.lift_fac_assoc,p.over]⟩,Hom.ext (IsClosedImmersion.lift_fac ..)⟩

theorem common (i : Z ⟶ X) (j : W ⟶ X) (p : P ⟶ X)
    [IsClosedImmersion i.hom] [IsClosedImmersion j.hom] [IsClosedImmersion p.hom]
    (e : p.hom.ker = i.hom.ker ⊔ j.hom.ker) :
    ∃ (u : P ⟶ Z) (v : P ⟶ W), IsPullback u v i j := by
  obtain ⟨u,hu⟩ := factors i p (by rw [e]; exact le_sup_left)
  obtain ⟨v,hv⟩ := factors j p (by rw [e]; exact le_sup_right)
  have := mono_of_hom i
  have := mono_of_hom j
  have := mono_of_hom p
  refine ⟨u,v,IsPullback.mk' (hu.trans hv.symm) ?_ ?_⟩
  · intro T a b h _
    apply (cancel_mono p).mp
    rw [← hu,← Category.assoc,← Category.assoc,h]
  · intro T a b h
    have k : p.hom.ker ≤ (a ≫ i).hom.ker := by
      rw [e]
      refine sup_le (Scheme.Hom.le_ker_comp a.hom i.hom) ?_
      rw [h]
      exact Scheme.Hom.le_ker_comp b.hom j.hom
    obtain ⟨c,hc⟩ := factors p _ k
    exact ⟨c,(cancel_mono i).mp (by rw [Category.assoc,hu,hc]),
      (cancel_mono j).mp (by rw [Category.assoc,hv,hc,h])⟩

structure Crossing (X : SchFT ℚ) (d : ℕ) where
  Z : SchFT ℚ
  W : SchFT ℚ
  P : SchFT ℚ
  z : Z ⟶ X
  w : W ⟶ X
  u : P ⟶ Z
  v : P ⟶ W
  clZ : IsClosedImmersion z.hom
  clW : IsClosedImmersion w.hom
  pb : IsPullback u v z w
  smZ : Smooth Z.π
  smW : Smooth W.π
  smP : Smooth P.π
  conn : PathConnectedSpace (Z.pt ratCx)
  meet : Nonempty (P.pt ratCx)
  dz : ∀ x, Z.π.rdim x = d
  dw : ∀ x, W.π.rdim x = d
  dp : ∀ x, P.π.rdim x = 0

theorem crossing {d : ℕ} (wl : Boundary) [IsProper X.π] [PathConnectedSpace (X.pt ratCx)]
    (hd : 0 < d) (dim : ∀ x, X.π.rdim x = 2*d)
    {T V : Fin d → X.X.IdealSheafData} (sn : X.π.SNC (Sum.elim T V))
    (at' : ∀ i, IsAffineOpen (T i).support.compl)
    (av : ∀ i, IsAffineOpen (V i).support.compl) :
    ∃ C : Crossing X d, C.z.hom.ker = ⨆ i, T i ∧ C.w.hom.ker = ⨆ i, V i := by
  have st : X.π.SNC T := sn.restrict (e := Sum.inl) Sum.inl_injective
  have sv : X.π.SNC V := sn.restrict (e := Sum.inr) Sum.inr_injective
  let s := algebraMap ℚ ℂ
  have le : Fintype.card (Fin d) < 2*d := by simp;omega
  obtain ⟨Z,i,ci,ei,si,di,_,hi⟩ := complete s wl st at' dim le.le
  obtain ⟨W,j,cj,ej,sj,dj,_⟩ := complete s wl sv av dim le.le
  have a : ∀ k, IsAffineOpen ((Sum.elim T V) k).support.compl := Sum.rec at' av
  have card : Fintype.card (Fin d ⊕ Fin d) = 2*d := by simp [two_mul]
  obtain ⟨P,p,cp,ep,sp,dp,me,_⟩ := complete s wl sn a dim card.le
  have e : p.hom.ker = i.hom.ker ⊔ j.hom.ker := by
    rw [ei,ej,ep]
    refine le_antisymm (iSup_le ?_) (sup_le (iSup_le fun a =>
      le_iSup_of_le (.inl a) le_rfl) (iSup_le fun a => le_iSup_of_le (.inr a) le_rfl))
    rintro (a|a)
    · exact le_sup_of_le_left (le_iSup T a)
    · exact le_sup_of_le_right (le_iSup V a)
  obtain ⟨u,v,pb⟩ := common i j p e
  exact ⟨⟨Z,W,P,i,j,u,v,ci,cj,pb,si,sj,sp,hi le,me,
    fun x => (di x).trans (by rw [Fintype.card_fin]; omega),
    fun x => (dj x).trans (by rw [Fintype.card_fin]; omega),
    fun x => (dp x).trans (by omega)⟩,ei,ej⟩

end AbsoluteHodge.Bridge.Disk.Layers
