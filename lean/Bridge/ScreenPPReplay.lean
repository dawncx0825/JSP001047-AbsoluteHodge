module
public import Bridge.ScreenPPRecovery
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Recover the desired assignment from one projected orbit disk.
Take the meet with a fixed pole, adjoin the conjugate copy, and finally
adjoin the dormant part. Each intermediate length is constant. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

attribute [local instance] Arena.Facts.holds FullBand.Numeric.holds StateLaws.holds StepMotion.holds
  Stove.holds Lens.holds Nesting.holds BandStepComparison.holds DigitBand.CropLaw.holds
  AmbientSpace.AmbientLaw.holds AmbientSpace.StepLaw.holds
  ThermalInput.of_prerequisites Direct.of_prerequisites
open FlagInterpolation.TransverseCharts FlagInterpolation.Station
open Matrix
open scoped Alphabet

variable {Ω I : Type} [Digit] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    [Fintype I] [DecidableEq I] {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    {ξ : Splits} {w : I → ℤ} {d : Ω → I → ℝ} {H : Ω → Region} {M : ℕ}

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

omit [Digit] in
lemma half_inside {u : Ultrafilter Ω} {z : Ω → ℂ}
    (hz : ∀ᶠ i in u, ‖z i‖ ≤ 1/2) : OnDisk u z :=
  hz.mono fun _ hi => mem_closedBall_zero_iff.mpr (hi.trans (by norm_num))

section
omit [B.VanishingBatch] [Fintype I] [DecidableEq I]
variable {X : Ω → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  {a b c : (Ω → ℂ) → Obj B X}
local notation "Plays" => FillsOn t.l t.u (fun _ => 1/2)

lemma plays_const {x : Obj B X} (h : Obj.Band t.l t.u x) : Plays (fun _ => x) := by
  obtain ⟨p,hp,hc⟩ := h.exists_caps
  exact ⟨fun i _ => p i,fun i => ⟨WHolo.const ..,fun _ _ => hc i⟩,fun _ _ => hp⟩

lemma plays_inf (ht : t.l ≤ t.u) (p : Plays a) (q : Plays b)
    (h : ∀ z, OnDisk B.U z → a z ⊓ b z = c z)
    (len : ∀ z w, OnDisk B.U z → OnDisk B.U w → (c z).length = (c w).length) :
    Plays c := by
  have l : Level (fun _ => 1/2) (a ⊓ b) := by
    intro z w hz hw
    rw [Pi.inf_apply,Pi.inf_apply,h z (half_inside hz),h w (half_inside hw)]
    exact len z w (half_inside hz) (half_inside hw)
  obtain ⟨f,hf,r⟩ := mix_inf (fun _ => by norm_num) ht p q l
  refine ⟨f,hf,fun z hz => ?_⟩
  rw [← h z (half_inside hz)]
  exact r z hz

lemma plays_sup (ht : t.l ≤ t.u) (p : Plays a) (q : Plays b)
    (h : ∀ z, OnDisk B.U z → a z ⊔ b z = c z)
    (len : ∀ z w, OnDisk B.U z → OnDisk B.U w → (c z).length = (c w).length) :
    Plays c := by
  have l : Level (fun _ => 1/2) (a ⊔ b) := by
    intro z w hz hw
    rw [Pi.sup_apply,Pi.sup_apply,h z (half_inside hz),h w (half_inside hw)]
    exact len z w (half_inside hz) (half_inside hw)
  obtain ⟨f,hf,r⟩ := mix_sup (fun _ => by norm_num) ht p q l
  refine ⟨f,hf,fun z hz => ?_⟩
  rw [← h z (half_inside hz)]
  exact r z hz
end

variable {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I} {F : Ω → ℂ → Tape ℂ I}
  {G : Tape (UltraGerm B.U ℂ) I}

lemma replay_plus (s : S.Pitched P σ) (q : Trick I S ξ) (e : BracketLaw S d H)
    (range : InScale S.N p) (cam : Camera B.U F p g)
    (pr : Projected S d H p g) : Sound (t := t) H (plusActive S ξ d H F) := by
  have len z z' (hz : OnDisk B.U z) (hz' : OnDisk B.U z') :
      (plusActive S ξ d H F z).length = (plusActive S ξ d H F z').length :=
    e.size (fronts s q ((sample_shows cam hz).fits_iff.mpr range)).1
      (fronts s q ((sample_shows cam hz').fits_iff.mpr range)).1
      (front_lengths s q range cam hz hz').1
  have ht := band_onBand (returnToLattice d (tip S ξ I)) H
  exact ⟨len,plays_inf ht.ordered pr (plays_const ht)
    (fun _ hz => isolate_shot s q e range cam hz) len⟩

lemma replay_minus (e : BracketLaw S d H)
    (a : Sound (t := t) H (plusActive S ξ d H F)) :
    Sound (t := t) H (minusActive S ξ d H F) := by
  let v := fun i => flipBand I (H i)
  have eq z : minusActive S ξ d H F z =
      (plusActive S ξ d H F z).relabel (fun i => (v i).toEquiv) := e.conj _
  have hv : B.QuasiAdditiveEquiv (fun i => (v i).toEquiv) := .addEquiv _
  constructor
  · intro z z' hz hz'
    rw [eq,eq,Obj.length_relabel hv,Obj.length_relabel hv,a.length z z' hz hz']
  obtain ⟨x,b,y⟩ := a.fills
  refine ⟨fun i z => run (v i).toEquiv (x i z),
    fun i => ⟨(b i).1.map (PreservesInterpolation.wMap_run _),
    fun z hz => ((b i).2 z hz).run (v i)⟩,fun z hz => ?_⟩
  rw [eq]
  exact (y z hz).run v

lemma replay_active (s : S.Pitched P σ) (q : Trick I S ξ) (e : BracketLaw S d H)
    (range : InScale S.N p) (cam : Camera B.U F p g)
    (a : Sound (t := t) H (plusActive S ξ d H F))
    (b : Sound (t := t) H (minusActive S ξ d H F)) : Sound (t := t) H (active S ξ d H F) := by
  let v z := doubleUp (front S ξ (sample B.U F z))
  have ok z (hz : OnDisk B.U z) :
      v z ∈ Set.Icc (S.bottom I) (S.top I) ∧ active S ξ d H F z = bracket d H (v z) := by
    obtain ⟨l,r,both⟩ := fronts s q ((sample_shows cam hz).fits_iff.mpr range)
    exact ⟨⟨both.1,both.2.trans q.bulb.hi⟩,(e.join l r).symm⟩
  have len z z' (hz : OnDisk B.U z) (hz' : OnDisk B.U z') :
      (active S ξ d H F z).length = (active S ξ d H F z').length := by
    rw [(ok z hz).2,(ok z' hz').2]
    exact e.size (ok z hz).1 (ok z' hz').1 (front_lengths s q range cam hz hz').2
  exact ⟨len,plays_sup (sub_pos.mp s.width).le a.fills b.fills (fun _ _ => rfl) len⟩

lemma replay (s : S.Pitched P σ) (q : Trick I S ξ) (e : BracketLaw S d H)
    (hd : ComparableFrames S.K w d) (range : InScale S.N p)
    (cam : Camera B.U F p g) (pr : Projected S d H p g)
    (hg : Fits S.N G) : Replay S ξ w d H p g F G := by
  have a := replay_plus s q e range cam pr
  have b := replay_minus e a
  have c := replay_active s q e range cam a b
  have join z (hz : OnDisk B.U z) := join_shot s q e hd range cam hz hg
  have len z z' (hz : OnDisk B.U z) (hz' : OnDisk B.U z') := total_length s q e hd range cam hz hz' hg
  have fixed := band_onBand (returnToLattice d (doubleUp (hold S ξ (move d G)))) H
  exact ⟨fun _ hz => isolate_shot s q e range cam hz,join,a,b,c,
    len,plays_sup fixed.ordered c.fills (plays_const fixed) join len⟩

end AbsoluteHodge.Bridge.PP
