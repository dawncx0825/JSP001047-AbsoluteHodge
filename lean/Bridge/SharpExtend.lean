module
public import Bridge.SharpFinal
/- Adapted from OpenAI/math, Apache-2.0, see OpenAI-Apache-2.0.txt.
   lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
   revision 0364b3e06d1c3b91010358658966a9ae79491f15
   Changes: separate extension and Morse detection from acyclicity.
   Work in one degree and keep the fiber and transport explicit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti MumfordTate.M.Pencil Milnor Curves Plane VanPacket
open scoped unitInterval
set_option maxHeartbeats 1900000
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {a b : F.good} {n : ℤ} {U V : Set ℂ}

structure LocalPencil (F : VanPacket X (B × ℂ)) (s : B) (d : ℕ) (N : Set (F.PB s)) : Prop
    extends IsPencil d F.f F.good s N where
  joined : PathConnectedSpace F.good

namespace LocalPencil
variable {d : ℕ} {N : Set (F.PB s)} (p : LocalPencil F s d N)
include p

lemma exists_over (r : Region U) (u : U.Nonempty) : ∃ a, F.Over s U a := by
  by_contra h
  obtain ⟨z,zu⟩ := u
  exact infinite_of_mem_nhds z (r.isOpen.mem_nhds zu)
    (p.cofinite.subset fun w hw good => h ⟨⟨_,good⟩,rfl,hw⟩)

lemma path (r : Region U) (ha : F.Over s U a) (hb : F.Over s U b) :
    ∃ q : Path a b, ∀ i, F.Over s U (q i) := by
  obtain ⟨q,hq⟩ := r.joined p.cofinite
    ⟨ha.mem,fun h => h (mem_preimage.mpr (ha.base_eq.symm ▸ a.2))⟩
    ⟨hb.mem,fun h => h (mem_preimage.mpr (hb.base_eq.symm ▸ b.2))⟩
  exact ⟨{
    toFun i := ⟨line s (q i), not_not.mp (hq i).2⟩
    source' := Subtype.ext (by dsimp; rw [q.source,ha.base_eq])
    target' := Subtype.ext (by dsimp; rw [q.target,hb.base_eq])
  }, fun i => ⟨rfl,(hq i).1⟩⟩

lemma clean_abs (dis : Disjoint U (F.pr s '' N))
    (ha : F.Over s U a) (r : Support.ExhaustiblyCollapses (⟨_,ha.mem⟩ : U)) (j : ℤ) :
    Bijective (pullH ℚ (Support.inc ha.subset) j) := by
  let lift : C(F.Y a,F.pr s ⁻¹' U) :=
    ⟨fun x => ⟨⟨(x.1,a.1.2),
      (show F.f x.1 = a.1 from x.2).trans ha.base_eq.symm⟩,ha.mem⟩, by fun_prop⟩
  let h := subRep _ _ (F.fst_range_Z (U := U) s)
  have eh : IsHomeomorph h :=
    isHomeomorph_subRep ((F.fst s).comp (subVal _)) _ ((F.fst_embedding s).comp .subtypeVal) _
  rw [show Support.inc ha.subset = h.comp lift from rfl,pullH_comp,LinearMap.coe_comp]
  have := F.sep
  refine Bijective.comp (CanMove.bijective_pull_fiber ℚ
    (slice (F.pr s) U) (proper_slice _ (F.pr_proper s) U)
    r ?_ lift ?_ ?_ j) (pullH_bijective ℚ h eh j)
  · exact fun z => CanMove.slice (p.move _ (fun hz =>
      disjoint_left.mp dis z.2 ⟨_,hz,rfl⟩))
  · exact IsEmbedding.of_comp lift.continuous h.continuous (.inclusion ha.subset)
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro (hz : slice _ _ z = _)
      have e : F.pr s z.1 = a.1.2 := congrArg Subtype.val hz
      exact ⟨⟨_, (F.fst_square s z.1).trans ((congrArg _ e).trans ha.base_eq)⟩,
        Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))⟩

lemma clean (r : Region U) (dis : Disjoint U (F.pr s '' N))
    (ha : F.Over s U a) (n : ℤ) :
    Bijective (subForget ℚ ha.subset n) := by
  apply subForget_bijective_of_inc
  exact p.clean_abs dis ha (.convex r.convex _)

lemma join (r : Region U) (v : Region V)
    (dis : Disjoint (U ∩ V) (F.pr s '' N))
    {ha : F.Over s U a} {ha' : F.Over s V a}
    {x : F.E ℚ n a} (ex : Extends ha x) (ex' : Extends ha' x) :
    Extends (ha.mono (subset_union_left (t := V))) x := by
  obtain ⟨y,hy⟩ := ex
  obtain ⟨z,hz⟩ := ex'
  obtain ⟨w,hw⟩ := Support.exists_lift ℚ
    (F.Z_mono s subset_union_left) (F.Z_mono s subset_union_right)
    (fun t => by
      rw [(F.Z_open s r.isOpen).interior_eq,(F.Z_open s v.isOpen).interior_eq]
      exact t.2.2.imp (fun h => ⟨t.2.1,h⟩) (fun h => ⟨t.2.1,h⟩))
    (F.Z_mono s inter_subset_left) (F.Z_mono s inter_subset_right)
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩) y z
    ((p.clean (r.inter v) dis ⟨ha.eq,ha.mem,ha'.mem⟩ n).1 (by
      rw [subForget_subForget,subForget_subForget,hy,hz]))
  exact ⟨w, by rw [← subForget_subForget ℚ ha.subset
    (F.Z_mono s subset_union_left),hw,hy]⟩


/-- Extend over the entire pencil, with all transports retained. -/
lemma globalize (x : F.E ℚ n a)
    (near : ∀ z ∈ N, ∃ D ∈ 𝓝 (F.pr s z),
      ∀ U ⊆ D, U ∈ 𝓝 (F.pr s z) →
        ∃ b, ∃ hb : F.Over s U b, ∀ q : πpath a b,
          Extends hb (F.tr ℚ n q x)) :
    ∀ b, ∀ hb : F.Over s univ b, ∀ q : πpath a b, Extends hb (F.tr ℚ n q x) := by
  let win U := ∀ c, ∀ hc : F.Over s U c, ∀ q : πpath a c, Extends hc (F.tr ℚ n q x)
  have single {U} (r : Region U) {b} (hb : F.Over s U b)
      (h : ∀ q : πpath a b, Extends hb (F.tr ℚ n q x)) : win U := by
    intro c hc q
    obtain ⟨l,hl⟩ := p.path r hc hb
    obtain ⟨y,hy⟩ := h (q.trans (.mk l))
    exact ⟨y, (F.tr ℚ n (.mk l)).injective (by
      rw [F.tr_lift ℚ n l _ (fun i => (hl i).subset) _ hb.subset, hy,tr_trans_apply])⟩
  refine Plane.cut win (F.pr s '' N)
    (p.cofinite.subset (by rintro _ ⟨z,hz,rfl⟩; exact p.bad z hz))
    (fun _ r dis _ hb _ => (p.clean r dis hb n).2 _)
    ?_ ?_ .univ
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨D,d,h⟩ := near z hz
    refine ⟨D,d,fun U sub r zu => ?_⟩
    obtain ⟨b,hb,l⟩ := h U sub (r.isOpen.mem_nhds zu)
    exact single r hb l
  · intro U V u v r dis hu hv
    rcases U.eq_empty_or_nonempty with rfl|nu
    · rwa [empty_union]
    rcases V.eq_empty_or_nonempty with rfl|nv
    · rwa [union_empty]
    obtain ⟨b,hb⟩ := p.exists_over (u.inter v) (u.crossing v r nu nv)
    have bi := hb.mono inter_subset_left
    exact single r (bi.mono subset_union_left) fun q =>
      p.join u v dis (hu b bi q) (hv b (hb.mono inter_subset_right) q)

#print axioms globalize
end LocalPencil
end AbsoluteHodge.Bridge.Affine.Pencil
