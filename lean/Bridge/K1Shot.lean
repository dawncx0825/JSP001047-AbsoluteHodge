module
public import Bridge.K1Steady

/-! The single recovery shot is a seed in the same compiler as the probe.
Its phase response therefore has a modulus uniform in the replica count. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating
open scoped Alphabet
variable [Digit] [OriginalSpaceLaws]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {song : Spin → BlockStates ι R c.fuel.A}
    {J T : ℝ} {z : B × Fin N}

abbrev lightShot (ι : B → Type) [∀ z, Finite (ι z)]
    (p : Plan R N) (J T : ℝ) (z : B × Fin N) :=
  SeedTree.shot (P := p.inputsOf ι) z (p.wick ι z J (J+T))

def shotFace (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (c : GateScale k) (J T : ℝ) (z : B × Fin N) (n : ℕ) (θ : Torus) :=
  ((counter k M n).render (g n) (lightShot ι p J T z)).eval c.pod.C
    (ℓ.play c.pod.b σ (fun _ => θ))

local notation "s" => slotStudy ℓ σ g I song J T z

set_option maxHeartbeats 800000 in
lemma shot_dist (hJ : 0 ≤ J) (hT : 0 ≤ T) (n : ℕ) (θ θ' : Torus) :
    dist ((s).moved n θ) ((s).moved n θ') =
      dist (shotFace ℓ σ g c J T z n θ) (shotFace ℓ σ g c J T z n θ') := by
  let u := fest I M
  have eq (x : Torus) : shotFace ℓ σ g c J T z n x =
      run (u.turnGate ι p z n) (TorchScene.moved c.fuel n
        (duetRack (ι z.1) (p.bin z).r).partition J (J+T) (act ℓ σ g I x n z)) := by
    exact (ArithmeticPlans.eval_render (u.K n) c.fuel.C
      (ℓ.play c.pod.b σ (fun _ => x)) (g n) (lightShot ι p J T z)).trans
      (u.shot ι p (act ℓ σ g I x) z n hJ (add_nonneg hJ hT))
  rw [eq, eq, dist_run, Study.moved, Study.moved, AuxiliaryCompletion.dist_put]
  rfl

theorem shot_uniform {D : ℕ} {P : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (crew : ∀ n, Crew VolumeComparison.tick atTop k (signal k n) 1 (M n))
    (basic : ∀ n z, P n _ (g n z))
    (rev : ∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ n,
      Jet.Reverb D ε ρ (signal k n) ℓ σ c.pod (P n))
    (w : ℝ) (hw : width (p.M ι z × p.M ι z) ≤ w * Real.log k) (space : w + 1 ≤ D)
    (depth : (shape (lightShot ι p J T z).menu).depth ≤ D)
    (bound : (shape (lightShot ι p J T z).menu).bound ≤ D) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ n θ θ', dist θ θ' ≤ ρ →
      |(s).diag n θ - (s).diag n θ'| ≤ ε := by
  intro ε he
  obtain ⟨ρ,hρ,hs⟩ := rev (ε / Real.sqrt 2) (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro n θ θ' near
  have hk : 1 < k := one_lt_two.trans_le c.large
  have hk0 := zero_lt_one.trans hk
  let m := counter k M n
  let x := lightShot ι p J T z
  have cap := page_capacity hk.le (crew n)
  have mass := ((cap.page _ hw).prod cap.mode).mono space
  have narrow := mass.narrow c.free
  rw [← c.step] at narrow
  have dep := (shape_render m (g n) hk0 x).depth_eq.le.trans depth
  have tep : (m.render (g n) x).Tepid atTop Digit.val (D*k) := (format_render m (g n) hk0 x).tepid.mono (mul_le_mul_of_nonneg_right bound hk0.le)
  have cost := (hs n).bound _ (ArithmeticPlans.all_render m (g n) (basic n) x)
    hk0 narrow dep (tep.narrow c.free) Digit.prime.one_lt
    (Fact.out (p := FlagTests.FlagTemplateLaws c.fuel.C))
    (fun _ => θ) (fun _ => θ') (Eventually.of_forall fun _ => near)
  rw [Study.diag_eq,Study.diag_eq,show c.fuel.k = k from rfl,← sub_div,abs_div,abs_of_pos (uMac_pos hk n),
    div_le_iff₀ (uMac_pos hk n)]
  rw [dist_comm ((s).edge n) ((s).moved n θ),dist_comm ((s).edge n) ((s).moved n θ')]
  refine (abs_dist_sub_le _ _ _).trans ?_
  rw [shot_dist hJ hT]
  exact cost.trans_eq (by unfold uMac; ring)

end AbsoluteHodge.Bridge.K1
