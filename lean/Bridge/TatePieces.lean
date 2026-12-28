module
public import Bridge.AffinePacking

/-! Tate pieces in products, using the reindexing maps of upstream
MarkedSystems/SystemMaps. The same compactification works in all degrees. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Disk AbsoluteHodge.Bridge.Affine
open HodgeSystem.ReindexedSystem
set_option maxHeartbeats 1300000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : HodgeSystem 2 W I} {B : HodgeSystem 2 W J} {Y : SchFT W.A} {d : ℤ}

abbrev line (W : Hall) (i : ℤ) := HodgeSystem.tate 2 W i

theorem combine_line (W : Hall) (i j : ℤ) :
    (line W (i+j)).SQ ((line W i).tensor (line W j)) :=
  (HodgeSystem.ReindexedSystem.powers 2 W i j (Equiv.prodUnique Unit Unit)).symm.mono.sq

theorem smaller (h : Piece Y d B) (s : A.SQ B) : Piece Y d A :=
  ⟨h.1, fun n m R r => s.trans (h.2 n m R r)⟩

def Ladder (S : SNC W.A) (i j : ℤ) (n : ℕ) : Prop :=
  PureInterior S ∧ ∀ k : ℕ, k ≤ n → Piece S.U (i*k) (line W (j*k))

theorem build_ladder (S : SNC W.A) (i j : ℤ) (ds : PureInterior S)
    (a : Piece S.U 0 (line W 0)) (b : Piece S.U i (line W j)) (n : ℕ) :
    ∃ Z : SNC W.A, Ladder Z i j n := by
  induction n with
  | zero =>
    refine ⟨S,ds,?_⟩
    intro k le
    obtain rfl : k = 0 := by omega
    simpa using a
  | succ n ih =>
    obtain ⟨Z,dz,h⟩ := ih
    refine ⟨pairProduct S Z,ds.prod dz,fun k hk => ?_⟩
    cases k with
    | zero =>
      have u := h 0 (Nat.zero_le _)
      simp only [Nat.cast_zero,mul_zero] at u ⊢
      exact smaller (a.prod u (add_zero 0) (compatible_product S Z))
        (by simpa using combine_line W 0 0)
    | succ k =>
      have u := h k (by omega)
      have eq (r : ℤ) : r+r*k = r*(↑(k+1) : ℤ) := by push_cast; ring
      exact smaller (b.prod u (eq i) (compatible_product S Z))
        (by rw [← eq j]; exact combine_line W _ _)

#print axioms build_ladder
end AbsoluteHodge.Bridge.RankTest.Tate
