module
public import Bridge.ScreenPPSlab
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.RecursionProof

/-! Apply the comparator recursion to a bi-infinite path. Recover all lattice identities, global purity, and uniform speed on a finite square. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

open Grid
open scoped Alphabet Topology

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {K : LogScale B.U} {P : PairGauge}
    {N : ℕ} {speed : ℕ → ℝ} {W : Square B t}

open Grid.PuiseuxBounds

variable [FullBandLaws] [Vec.Speed] [Vec.MoreSpeed]
  {m z p q : ComplexBand B t Unit} {x : ℤ → ComplexBandFamily B t Unit}
  {b : Bond} {c w : ℝ} {r : GridRateBounds}

omit [B.VanishingBatch] [Vec.Speed] [Vec.MoreSpeed] in
lemma path_axis (h : Grid.Path P K q p b c x) (k : Ω) : Axis whole K b c x k := by
  refine ⟨Set.range (fun j => x j k), ⟨⟨(Real.exp_pos _).le, ?_, ?_⟩, ?_⟩,
    fun i _ _ => ⟨i.1,rfl⟩⟩
  · rintro _ ⟨j,rfl⟩
    exact h.maxwell j k
  · rintro _ ⟨j,rfl⟩ _ ⟨l,rfl⟩
    exact h.shear j l k
  · rintro _ ⟨j,rfl⟩
    exact h.close j k

omit [Vec.Speed] [Vec.MoreSpeed] in
lemma mark_cell (h : Grid.Path P K q p b c x) (ctr : Center m z p q)
    (recp : Recipe true x W) (cells : ∀ i, Covers Cell W.node i) :
    Mark W m z p q := by
  have he : W.node (0,1) = q := by
    rw [Square.node, recp.line _ (by rfl)]; exact h.zero
  have hf : W.node (1,0) = p := by
    rw [Square.node, recp.line _ (by rfl)]; exact h.one
  have ha : W.node (0,1) ⊓ W.node (1,0) = W.node (0,0) := (cells (0,1)).meet
  have hb : W.node (0,1) ⊔ W.node (1,0) = W.node (1,1) := (cells (0,1)).join
  refine ⟨?_, ?_, hf, he⟩
  · rw [← ha, he, hf, inf_comm, ctr.meet]
  · rw [← hb, he, hf, sup_comm, ctr.join]

omit [Vec.Speed] [Vec.MoreSpeed] in
lemma square_pure (mark : Mark W m z p q) (ctr : Center m z p q)
    (cells : ∀ i, Covers Cell W.node i) {i} (hi : In N i) : (W.node i).Pure := by
  have rise' : Rises W N := by
    intro i j _ _ h
    rcases cover_iff.mp h with hj | hj <;> subst j
    · exact ⟨true, (cells i).highLeft⟩
    · have h := (cells (i + (0,1))).lowLeft
      rw [PuiseuxBounds.floor,add_sub_cancel_right] at h
      exact ⟨false,h⟩
  have base : (W.node (bottom N)).Pure :=
    (rise'.saturated (in_bottom N) (in_zero N) (in_zero N).lower).pure_iff.mpr
      (by rw [mark.marker_eq]; exact ctr.pure)
  exact (rise'.saturated (in_bottom N) hi hi.lower).pure_iff.mp base

def pathSpeed (r : GridRateBounds) (c : ℝ) (N : ℕ) := speedCap r c (2*N+1)

lemma path_core (tr : B.Trace K) (ac : Across P B t r)
    (s : Signs P B K t) (hn : 1 ≤ N) (hw : 0 < t.width) (wu : t.width ≤ w)
    (h : Grid.Path P K q p b c x) (ctr : Center m z p q) (recp : Recipe true x W) :
    Mark W m z p q ∧ Grid.Core P K N (pathSpeed r c N) W ∧
    Grid.All K N (pathSpeed r c N) (tension w b (2*N+1)) W := by
  have ht (k : Ω) := Axis.tempered recp wu (tr.one_lt k).le (path_axis h k)
  have gc := kilned ac (Eventually.of_forall ht)
  have cheap := gc.cost recp (parallel ac) (fun i _ _ _ => h.cost i.1)
  have cells := gc.cells tr s cheap recp h
  have mark := mark_cell h ctr recp cells
  have hd {i} (hi : In N i) : whole.s i ∧ depth whole.z i ≤ 2*N+1 := by
    refine ⟨trivial, ?_⟩
    simp only [depth, whole, Grid.total, In] at hi ⊢
    omega
  have all : Grid.All K N (pathSpeed r c N) (tension w b (2*N+1)) W :=
    ⟨fun _ k hi => (ht k).close _ ⟨_, hd hi⟩,
      fun _ k hi => ((ht k).ready _).1 ⟨_, hd hi⟩ |>.maxwell,
      fun f k hf => Tempered.rate ac (tr.one_lt k).le (ht k) f _ (fun i => hd (hf i))⟩
  have lattice := paste W.node (fun i => (cells i).meet) (fun i => (cells i).join)
  refine ⟨mark, ⟨hw, hn, fun _ _ => gc.good trivial,
    ⟨_,fun i hi => .of_forall (fun k => all.close i k hi)⟩, fun f hf => .of_forall
      (fun k => all.rate f k hf), ?_, fun i j _ _ => (lattice i j).1,
    fun i j _ _ => (lattice i j).2, ?_, ?_, fun _ hi => square_pure mark ctr cells hi,
    fun i _ => gc.conjugate recp h.conj i⟩, all⟩
  · intro i j e
    rw [e.eq]
    exact cheap i trivial trivial
  · rintro i j _ _ rfl
    exact (cells i).highLeft
  · rintro i j _ _ rfl
    have l := (cells (i + (0,1))).lowLeft
    rwa [PuiseuxBounds.floor,add_sub_cancel_right] at l

end AbsoluteHodge.Bridge.PP
