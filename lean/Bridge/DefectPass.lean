module
public import Bridge.DefectMark

/-! On the universal cover of the base, evaluate the projected vector
in the fiber at the original marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X : QP R} (hX : X.Proj)
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [SimplyConnectedSpace B]
    {n : ℤ} {f : A → R →+* ℂ} (hf : Continuous f)

theorem shortTests.split_eq {l : B → A} (hl : Continuous l)
    (ht : shortTests hX (n := n) hf hl) {g : B → R →+* ℂ} (hg : Continuous g)
    (e : g = f ∘ l) (z : B) (v : (X.B (g z) ℂ).slice n)
    (hv : ∃ w : (X.B (f (l z)) ℂ).slice n, HEq w v ∧ geomFixed hX hf (l z) w) :
    splitAlong hX hg z v := by
  subst g
  obtain ⟨w,hw,h⟩ := hv
  cases eq_of_heq hw
  exact shortTests.split hX hf hl ht z v h

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj)

def evalHall (W : Hall) : C(W.Pt, W.A →+* ℂ) :=
  ⟨fun u => u.toRingHom, continuous_ringHom_iff.mpr fun a => Sol.continuous_apply a⟩

def markEval (W : Hall) : C(W.Mark, W.A →+* ℂ) := (evalHall W).comp W.loc

def passEval (F : Pass Z W) : C(Z.Pt, W.A →+* ℂ) := (evalHall W).comp F.pt

theorem eq_passEval (F : Pass Z W) :
    markEval W ∘ F.lift = passEval F ∘ Z.loc :=
  funext fun x => congrArg (evalHall W) (F.loc_lift x)

abbrev fiber (Y : QP W.A) (n : ℤ) (x : W.Mark) :=
  (Y.B (markEval W x) ℂ).slice n

def carry (x y : W.Mark) (v : fiber Y n x) : fiber Y n y :=
  ride hY ((PathQ.some x y).push (markEval W).continuous) v

theorem carry_trans (x y z : W.Mark) (v : fiber Y n x) :
    carry hY y z (carry hY x y v) = carry hY x z v := by
  unfold carry
  rw [ride_trans,← PathQ.push_trans,Subsingleton.elim ((PathQ.some x y).trans _) (PathQ.some x z)]

theorem carry_refl (x : W.Mark) (v : fiber Y n x) : carry hY x x v = v := by
  unfold carry
  rw [Subsingleton.elim (PathQ.some x x) (.refl x),PathQ.push_refl,ride_refl]

def measured (v : fiber Y n W.zero) (p : ℤ) (x : W.Mark) : fiber Y n W.zero :=
  carry hY x W.zero (defect hY (markEval W x) n p (carry hY W.zero x v))

theorem measured_zero (v : fiber Y n W.zero) (p : ℤ) (x : W.Mark) :
    measured hY v p x = 0 ↔ (carry hY W.zero x v).val ∈ (Y.MH (markEval W x)).F p := by
  rw [← defect_zero_iff hY _ n p]
  unfold measured carry
  exact (ride_injective hY _).eq_iff' (map_zero ((hY.woven.motionQ ℂ _).slice n))

def fixedOnPass (v : fiber Y n W.zero) (F : Pass Z W) : Prop :=
  ∃ (z : Z.Mark) (w : (Y.B (passEval F (Z.loc z)) ℂ).slice n),
    HEq w (carry hY W.zero (F.lift z) v) ∧
      geomFixed hY (passEval F).continuous (Z.loc z) w

theorem measured_pass (v : fiber Y n W.zero) (F : Pass Z W)
    (ht : shortTests hY (n := n) (passEval F).continuous Z.loc.continuous)
    (hv : fixedOnPass hY v F) (p : ℤ) (x y : Z.Mark) :
    measured hY v p (F.lift x) = measured hY v p (F.lift y) := by
  obtain ⟨z,hz⟩ := hv
  have hs := shortTests.split_eq hY (passEval F).continuous Z.loc.continuous ht
    ((markEval W).continuous.comp F.lift.continuous) (eq_passEval F) z _ hz
  suffices e : ∀ t, measured hY v p (F.lift t) = measured hY v p (F.lift z) from
    (e x).trans (e y).symm
  intro t
  have he := hs t (PathQ.some z t) p
  rw [PathQ.push_comp _ F.lift.continuous (markEval W).continuous,
    Subsingleton.elim ((PathQ.some z t).push F.lift.continuous) (PathQ.some (F.lift z) (F.lift t))] at he
  change carry hY (F.lift z) (F.lift t) (defect hY (markEval W (F.lift z)) n p _) =
    defect hY (markEval W (F.lift t)) n p (carry hY (F.lift z) (F.lift t) _) at he
  rw [carry_trans] at he
  unfold measured
  rw [← he,carry_trans]

theorem measured_flat {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A} {idx : σ → ι}
    (c : ℕ → Couple W g idx) (v : fiber Y n W.zero)
    (ht : ∀ i, shortTests hY (n := n) (passEval (c i).pass).continuous (c i).Z.loc.continuous)
    (hv : ∀ᶠ i in atTop, fixedOnPass hY v (c i).pass)
    (p : ℤ) (d : fiber Y n W.zero → ℝ) :
    FlatAlong c (d ∘ measured hY v p) :=
  hv.mono fun i hi x y => congrArg d (measured_pass hY v _ (ht i) hi p x y)

end AbsoluteHodge.Bridge.Disk
