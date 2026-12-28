module
public import Bridge.OrbitFrameOnto

/-! Heights of the two target slots. The dormant bound follows from
opposite cuts, without supposing that the moving kernel is Hodge. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate Module
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] [DecidableEq n] {q : ℕ} {k : ℕ → ℝ}
    {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}
    {H : Pairing n}

private theorem height_pairs (F : Tape ℂ (Fin q)) {N : ℕ} (h : Fits N F)
    (hp : ∀ j : ℤ, q ≤ finrank ℂ (F j) + finrank ℂ (F (1-j))) :
    0 ≤ ht F := by
  let s := Finset.Ico (-(N:ℤ)) N
  let d (j : ℤ) := (finrank ℂ (F (j+1)) : ℤ)
  have hsum : (∑ j ∈ s, d (-1-j)) = ∑ j ∈ s, d j := by
    have hi (j : ℤ) (hj : j ∈ s) : -1-j ∈ s := by
      rw [Finset.mem_Ico] at hj ⊢; omega
    refine Finset.sum_bij (fun j _ => -1-j) hi ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ e;omega
    · intro b hb;exact ⟨_,hi b hb,by omega⟩
  have hle : (∑ _ ∈ s, (q:ℤ)) ≤ ∑ j ∈ s, (d j + d (-1-j)) := by
    apply Finset.sum_le_sum
    intro j _
    have he := hp (j+1)
    rw [show 1-(j+1) = -1-j+1 by omega] at he
    unfold d
    exact_mod_cast he
  have hc : (s.card : ℤ) = 2*(N:ℤ) := by
    rw [show s = _ from rfl,Int.card_Ico];omega
  rw [Finset.sum_add_distrib,hsum,Finset.sum_const,nsmul_eq_mul,hc] at hle
  have he : (∑ j ∈ s, d j) = ∑ j ∈ Finset.Ico (-(N:ℤ)) (N+1), d j := by
    apply Finset.sum_subset
    · intro j hj;rw [Finset.mem_Ico] at hj ⊢;omega
    · intro j hj hn
      rw [Finset.mem_Ico] at hj hn
      rw [show j = N by omega]
      simp [d,h.hi]
  rw [h.ht_cuts,finrank_pi,Fintype.card_fin,← he]
  linarith

theorem Normal.dormant_ht (h : Normal k B G π L) (hg : H.Pure G) (j : ℕ) :
    0 ≤ ht (dormant G π L (B j)) := by
  apply height_pairs _ (h.dormant_fits hg j)
  intro i
  rw [h.dormant_dim,h.dormant_dim]
  exact paired_steps hg π.toLinearMap h.surj h.real i

theorem Normal.dormant_height (h : Normal k B G π L) (hg : H.Pure G) (u : Ultrafilter ℕ) :
    0 ≤ ht (fuse u (fun j => dormant G π L (B j))) := by
  obtain ⟨j,hj⟩ := (ht_fuse (u := u) (F := fun j => dormant G π L (B j))
    (Eventually.of_forall fun j => h.dormant_fits hg j)).exists
  rw [← hj]
  exact h.dormant_ht hg j

variable [NeZero q]

theorem targetActive_ht (q : ℕ) [NeZero q] : ht (targetActive q) = (q:ℤ) - 1 := by
  let f : (Fin q → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hs : Function.Surjective f := fun y => ⟨fun _ => y,rfl⟩
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at he
  rw [targetActive,(step_fits _).ht_pos (by simp [step])]
  simp only [Nat.cast_one,Finset.Icc_self,Finset.sum_singleton,step]
  change (finrank ℂ (LinearMap.ker f) : ℤ) = _
  omega

theorem active_height (u : Ultrafilter ℕ) (q : ℕ) [NeZero q] :
    ht (fuse u fun _ => targetActive q) = (q:ℤ) - 1 := by
  obtain ⟨_,ha⟩ := (ht_fuse (u := u) (F := fun _ => targetActive q)
    (N := 1) (Eventually.of_forall fun _ => step_fits _)).exists
  exact ha.symm.trans (targetActive_ht q)

end AbsoluteHodge.Bridge.OrbitFrame
