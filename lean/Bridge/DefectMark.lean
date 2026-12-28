module
public import Bridge.DefectMotion
public import Bridge.SeedDefect

/-! A single marking identifies all defect vectors in one vector space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X : QP R} (hX : X.Proj)
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {n : ℤ} {f : A → R →+* ℂ} (hf : Continuous f)

def shortTests {l : B → A} (hl : Continuous l) : Prop :=
  ∀ x : B, ∀ᶠ y in 𝓝 x, ∃ γ : PathQ x y,
    ∀ v : (X.B (f (l x)) ℂ).slice n, geomFixed hX hf (l x) v →
      commutesAt hX hf (γ.push hl) v

theorem fixedPart.tests (h : fixedPart hX (n := n) hf) [PathConnectedSpace B]
    {l : B → A} (hl : Continuous l) : shortTests hX (n := n) hf hl :=
  fun x => Eventually.of_forall fun y => ⟨PathQ.some x y,h _ _ _⟩

def splitAlong {g : A → R →+* ℂ} (hg : Continuous g) (x : A)
    (v : (X.B (g x) ℂ).slice n) :=
  ∀ (y : A) (γ : PathQ x y), commutesAt hX hg γ v

theorem shortTests.split [SimplyConnectedSpace B] {l : B → A} (hl : Continuous l)
    (ht : shortTests hX (n := n) hf hl) (z : B)
    (v : (X.B (f (l z)) ℂ).slice n) (hv : geomFixed hX hf (l z) v) :
    splitAlong hX (hf.comp hl) z v := by
  let q (x : B) := (PathQ.some z x).push (hf.comp hl)
  let u (x : B) := ride hX (q x) v
  intro y γ p
  let d (x : B) := ride hX (q x).symm (defect hX ((f ∘ l) x) n p (u x))
  have hc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [ht x] with t ht'
    obtain ⟨δ,hδ⟩ := ht'
    let a := δ.push (hf.comp hl)
    have ev : geomFixed hX hf (l x) (u x) := by
      unfold u q
      rw [PathQ.push_comp _ hl hf]
      exact geomFixed_move hX hf hv _
    have em := hδ (u x) ev p
    rw [ride_push,ride_push] at em
    have e : (q x).trans a = q t := by
      unfold q a
      rw [← PathQ.push_trans,Subsingleton.elim ((PathQ.some z x).trans δ) (PathQ.some z t)]
    have eu : ride hX a (u x) = u t := by unfold u; rw [ride_trans,e]
    apply ride_injective hX (q t)
    unfold d
    rw [ride_trans,Path.Homotopic.Quotient.symm_trans,ride_refl]
    change ride hX a _ = defect hX _ _ _ (ride hX a _) at em
    rw [eu] at em
    refine em.symm.trans ?_
    rw [← e, ride_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rfl
  have he := hc.apply_eq_of_preconnectedSpace z y
  have ez : q z = .refl _ := by unfold q; rw [Subsingleton.elim (PathQ.some z z) (.refl z)];rfl
  have ey : γ.push (hf.comp hl) = q y := by rw [Subsingleton.elim γ (PathQ.some z y)]
  unfold d u at he
  rw [ez,show (PathQ.refl ((f ∘ l) z)).symm = PathQ.refl _ from rfl,ride_refl,ride_refl] at he
  rw [ey,he,ride_trans,Path.Homotopic.Quotient.symm_trans,ride_refl]

end AbsoluteHodge.Bridge.Disk
