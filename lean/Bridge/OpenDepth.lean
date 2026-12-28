module
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh

/-! On a smooth projective diagram, classes of weight at most n-k come
from the part in diagram degrees at least k. Peel the lowest vertices,
using purity to get zero on them and strictness to keep the weight bound. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Geo.Mixed] {s : K →+* ℂ} {n w : ℤ}
    {A : Cell (SchFT K)}
local notation "P" => Betti.via (SFT.anFunctor (Sp.pt s)) ℂ

theorem weight_bottom_zero {x : A.HB (Sp.pt s) ℂ n} (hx : x ∈ A.W s ℂ n w)
    (i : A.ι) (hi : A.BotDegree i) (sm : Smooth (A.X i).π)
    (pr : IsProjective (A.X i).π) (h : w < n - A.deg i) :
    pullB (Sp.pt s) ℂ n (A.botIncl i hi) x = 0 := by
  have e : A.deg i + (n - A.deg i) = n := by omega
  have g := (shiftB_mem_W_iff (X := single (A.X i)) (s := s) (R := ℂ) (w := w) e
    (pullB (Sp.pt s) ℂ n (A.botIncl i hi) x)).mpr (pullB_mem_W (A.botIncl i hi) hx)
  rw [projective_W_bot s ℂ (A.X i) h, Submodule.mem_bot] at g
  exact ((single (A.X i)).shiftB (Sp.pt s) ℂ e).map_eq_zero_iff.mp g

theorem weight_short_zero (r : ℕ) (m : ℤ) (sm : ∀ i, Smooth (A.X i).π)
    (pr : ∀ i, IsProjective (A.X i).π) (lo : ∀ a, m ≤ A.deg a)
    (hi : ∀ a, A.deg a < m + r) (bd : ∀ a, w < n - A.deg a)
    {x : A.HB (Sp.pt s) ℂ n} (hx : x ∈ A.W s ℂ n w) : x = 0 := by
  induction r generalizing A m with
  | zero =>
    have none (a : A.ι) : False := by have := lo a; have := hi a; omega
    exact zero_of_pull_botIncl (A := A) (P) (fun i _ => (none i).elim) x
      (fun i => (none i).elim)
  | succ r ih =>
    let c := A.through m
    have hd (i : c.Lo) : A.BotDegree i.val :=
      fun j => le_trans (A.through_low m i) (lo j)
    have hr : x ∈ LinearMap.range (pullB (Sp.pt s) ℂ n c.proj) := by
      refine c.exact_of_botRestr_zero (P) hd x ?_
      intro i
      refine ⟨n - A.deg i.val, by omega, ?_⟩
      have z : (Cell.pull (P) (A.botIncl i.val (hd i))).H n x = 0 :=
        weight_bottom_zero hx _ (hd i) (sm _) (pr _) (bd _)
      rw [Cell.botRestr_apply, z, map_zero]
    have hh : x ∈ (c.high.W s ℂ n w).map (pullB (Sp.pt s) ℂ n c.proj) := by
      rw [map_W_pullB ℂ s n c.proj w]
      exact ⟨hr,hx⟩
    obtain ⟨y,hy,ey⟩ := hh
    have hy0 : y = 0 := by
      refine ih (A := c.high) (m+1) (fun i => sm i.val) (fun i => pr i.val)
        ?_ ?_ (fun i => bd i.val) hy
      · intro i
        have e : m < c.high.deg i := A.through_high m i
        omega
      · intro i
        change A.deg i.val < _
        have := hi i.val
        omega
    rw [← ey, hy0, map_zero]

theorem weight_high (k : ℕ) (sm : ∀ i, Smooth (A.X i).π)
    (pr : ∀ i, IsProjective (A.X i).π) (lo : ∀ a, 0 ≤ A.deg a)
    {x : A.HB (Sp.pt s) ℂ n} (hx : x ∈ A.W s ℂ n w) (hw : w ≤ n - k) :
    ∃ y : (A.through ((k:ℤ)-1)).high.HB (Sp.pt s) ℂ n,
      pullB (Sp.pt s) ℂ n (A.through ((k:ℤ)-1)).proj y = x := by
  let c := A.through ((k:ℤ)-1)
  have hz : pullB (Sp.pt s) ℂ n c.incl x = 0 := by
    refine weight_short_zero (A := c.low) k 0 (fun i => sm i.val) (fun i => pr i.val)
      (fun i => lo i.val) ?_ ?_ (pullB_mem_W c.incl hx)
    · intro i
      have e : c.low.deg i ≤ (k:ℤ)-1 := A.through_low _ i
      omega
    · intro i
      have e : c.low.deg i ≤ (k:ℤ)-1 := A.through_low _ i
      omega
  exact ((c.shortExact (P)).exact_mid n x).mp hz

#print axioms weight_high
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
