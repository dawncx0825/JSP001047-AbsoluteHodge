module
public import Bridge.OrbitFrameSchedule
public import Bridge.SeedRows

/-! Upper estimate in one scalar coordinate. The row sends both
filtrations at the base point to the weight-zero unit object. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet
attribute [local instance] binary

variable {n : Type} [Fintype n] {e : n → ℤ} {G : Filtration n}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H] {l r : ℝ}

def scalar (u : Ultrafilter ℕ) : Pack u Unit := Pack.one 0 (std 0)

theorem scalar_valid (u : Ultrafilter ℕ) (N : ℕ) : (scalar u).Valid N :=
  fun _ => fits_std.mpr (fun _ => by simp)

def intRow (e : n → ℤ) : Matrix Unit n ℤ := Matrix.of fun _ => e

theorem row_maps {F : Tape ℂ n} (hf : Antitone F)
    (he : ∀ x ∈ F 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0) :
    Maps F (std 0) ((intRow e).map (Int.cast : ℤ → ℂ)) := by
  intro i x hx
  apply mem_std.mpr
  intro a hi
  change (0:ℤ) < i at hi
  exact he x (hf (by omega : 1 ≤ i) hx)

theorem scalar_arrow (K : LogScale S.U) (hg : Antitone G)
    (he : ∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0) :
    (base S.U e G).Arrow K (scalar S.U) (matrixGerm S.U fun _ => intRow e) := by
  have hm (F : Tape ℂ n) (hf : Antitone F)
      (h : ∀ x ∈ F 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0) :
      Maps (fuse S.U (fun _ => F)) (std (0 : Unit → ℤ))
        ((matrixGerm S.U fun _ => intRow e).map (glow S.U)) := by
    rw [← fuse_std S.U]
    exact fuse_maps (M := fun _ => (intRow e).map (Int.cast : ℤ → ℂ))
      (Eventually.of_forall fun _ => row_maps hf h)
  have ha := hm (active e) (step_fits _).anti (fun _ hx => hx)
  have hd := hm G hg he
  refine ⟨.constGerm _,weight_zero _,?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact hd
  · exact hd

variable [Arena.Facts]

theorem scalar_size (t : Tint S K N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r) :
    t.C.size (t.obj H (scalar S.U)) = 2 * r := by
  have hs : Shows (std (R := UltraGerm S.U ℂ) (0 : Unit → ℤ)) 0 1 :=
    ⟨isUnit_one,push_one _⟩
  rw [obj_size t (scalar_valid _ _) rfl hbox hl hr,scalar,Lamp.form_one,hs.ht]
  simp

variable [DecidableEq n] {A : Pairing n}

theorem scalar_base (hg : A.Pure G)
    (he : ∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r) :
    t.C.size (bandPush t.C H (fun _ => oneRow (fun a => (e a : ℤ_[2])))
      (t.obj H (base S.U e G))) ≤ 2 * r := by
  refine le_trans ?_ (scalar_size t hbox hl hr).le
  apply t.C.size_strictMono.monotone
  apply t.C.back_le_iff.mpr
  refine (t.aimed H (fun _ => intRow e) (base_valid S.U e hg hn ha)
    (scalar_valid S.U N) (scalar_arrow K hg.anti he)).congr ?_
  intro j
  exact (copP_int (H j) (intRow e)ᵀ).symm

end AbsoluteHodge.Bridge.OrbitFrame
