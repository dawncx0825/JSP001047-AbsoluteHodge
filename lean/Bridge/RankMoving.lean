module
public import Bridge.RankSubtract
public import Bridge.RankLevel
public import Bridge.ScreenCommon

/-! Moving pure Hodge comparison after a prescribed pointed passage.
The fine comparison asks about arbitrary sequences of translates.
It does not assume that they have a prescribed valuation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies PeriodBounds.ReturnBounds PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open scoped BSD.Common.Analytic Alphabet
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
local notation "Key" => ArithmeticOrbits.InsertionMatch.Key
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Arrow data on one common band for the original and transported columns.
The exact integral lifts may be used since copP reads only the residues. -/
def TwoArrows (v : I → ℚ_[2]) (g : ℕ → GL I ℚ_[2]) (s : ℕ → ℕ) : Prop :=
  ∃ (S : Scale ℕ) (K L : ℕ → Region) (_ : S.Brief K) (_ : S.Brief L)
    (C : LabelOperators S) (P : C.Obj (Key Unit K)) (Y : C.Obj (Key I K)),
    (∀ n, (K n).len = (L n).len + (L n).len) ∧ (∀ n, (L n).len = s n) ∧
    0 < S.span (Key Unit L) ∧
    C.forward (fun n => fall _ (K n) (L n)) P = ⊥ ∧
    C.back (fun n => rise _ (L n) (K n)) Y = ⊤ ∧
    ∃ x y : ℕ → Matrix I Unit ℤ_[2],
      (∀ n i, (x n i () : ℚ_[2]) = v i) ∧
      (∀ n i, (y n i () : ℚ_[2]) = ((g n).val *ᵥ v) i) ∧
      C.Map (fun n => copP (K n) (x n)) P Y ∧ C.Map (fun n => copP (K n) (y n)) P Y

theorem two_arrows_exclude {v : I → ℚ_[2]} {g : ℕ → GL I ℚ_[2]} {s : ℕ → ℕ}
    (h : TwoArrows v g s) (d : ∀ j, AtDepth v (g j) (s j)) : False := by
  obtain ⟨S,K,L,bk,bl,C,P,Y,len,depth',room,upper,lower,x,y,hx,hy,a,b⟩ := h
  have eq (n i) : ‖(y n - x n) i ()‖ = ‖((g n).val *ᵥ v - v) i‖ := by
    change ‖((y n i () - x n i () : ℤ_[2]) : ℚ_[2])‖ = _
    rw [PadicInt.coe_sub,hy,hx,Pi.sub_apply]
  apply subtraction C P Y len room upper lower x y a b
  · intro n i
    rw [eq,depth']
    exact (d n).1 i
  · intro n
    simp_rw [eq,depth']
    exact (d n).2

def Fine (Γ : ℕ → Subgroup (GL (Option I) ℚ_[2])) (k : Stage) (v : I → ℤ) : Prop :=
  ∃ (ε : ℝ) (s : ℕ → ℕ), 0 < ε ∧ (∀ᶠ j in atTop, (k.k j)^ε ≤ (2:ℝ)^(s j)) ∧
    ∀ (N : ℕ) (g : ℕ → GL (Option I) ℚ_[2]), (∀ j, g j ∈ dualGroup (Γ (N+j))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TwoArrows (coords ℚ_[2] v) (g ∘ ψ) (fun j => s (N + ψ j))

theorem fine_exclusion {Γ : ℕ → Subgroup (GL (Option I) ℚ_[2])} {k : Stage} {v : I → ℤ}
    (four : ∀ j, LevelFour (dualGroup (Γ j))) (h : Fine Γ k v) : Exclusion Γ k v := by
  obtain ⟨ε,s,hε,price,arrows⟩ := h
  refine ⟨ε,hε,?_⟩
  by_contra bad
  rw [not_frequently] at bad
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bad.and price)
  have exists_bad (n : ℕ) :
      ∃ g ∈ dualGroup (Γ (N+n)), AtDepth (coords ℚ_[2] v) g (s (N+n)) := by
    by_contra all
    exact (hN (N+n) (by omega)).1 ⟨four _,s _,(hN (N+n) (by omega)).2,
      fun g hg hit => all ⟨g,hg,hit⟩⟩
  choose a ha hd using exists_bad
  obtain ⟨ψ,_,good⟩ := arrows N a ha
  exact two_arrows_exclude good fun j => hd (ψ j)

#print axioms fine_exclusion
end AbsoluteHodge.Bridge.RankTest
