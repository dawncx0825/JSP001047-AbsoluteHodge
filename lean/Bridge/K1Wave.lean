module
public import Bridge.K1Circuit
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ActionContinuity

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] {K : Type} [Field K]
    {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {k : ℝ} {c : GateScale k} {P : SeedTable}
    {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {N n : ℕ} {ε ρ : ℝ}
    {B : ∀ X : Reg ℕ, Fleet Bool K X → Prop}

local notation "W" => job ℓ g d q J t

theorem view_of_wave (r : Jet.Wave N ε ρ (signal k n) ℓ σ c.pod B)
    (basic : ∀ z, B _ (g n z))
    (cost : ∀ᶠ b in c.pod.b.U, ∀ z,
      ℓ.Sturdy σ (VolumeComparison.tick b) (N * signal k n) (g n z b)) :
    (W n).View k n N c.pod σ := by
  refine ⟨rated cost,?_,?_⟩
  · intro X s hs x
    apply r.fluid
    have h : (W n).Both B := render_all basic
    exact Script.all_iff.mpr fun _ hw => Seed.all_iff.mp h.1 _ (hs hw)
  intro X s hs x θ θ'
  have h : (W n).D.gates = [] := render_known
  rw [h] at hs
  have eq : s.eval (ℓ.play c.pod.b σ θ) = s.eval (ℓ.play c.pod.b σ θ') :=
    Script.eval_congr (Script.all_iff.mpr fun _ hw => False.elim (List.not_mem_nil (hs hw)))
  exact congrArg (fun a => a.act c.pod.C x) eq

/- The raw cloud estimate with constant ε / √2 controls the
macroscopically normalized distances uniformly in all replica counts. -/
set_option maxHeartbeats 900000 in
theorem scaled_of_reverb [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {B : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (form : ∀ n, (W n).Form k n N)
    (basic : ∀ n z, B n _ (g n z))
    (h : ∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ n,
      Jet.Reverb N ε ρ (signal k n) ℓ σ c.pod (B n)) :
    ScaledContinuity c ℓ σ g d q J t := by
  have enough (n) : (W n).A.All (B n) :=
    (show (W n).Both (B n) from render_all (basic n)).1
  refine ⟨?_,?_⟩
  · intro n
    obtain ⟨_,_,r⟩ := h 1 one_pos
    exact ((r n).fluid _ (enough n)).continuous
  intro δ hd
  obtain ⟨ρ,hρ,r⟩ := h (δ / Real.sqrt 2) (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro θ θ' near n
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) c.large
  obtain ⟨L,hL,tep,_⟩ := (form n).tepid
  have crew := (form n).crew.narrow c.free
  rw [← c.step] at crew
  rw [div_le_iff₀ (uMac_pos hk n)]
  have distBound := (r n).bound _ (enough n) (zero_lt_one.trans hk) crew
    (form n).depthA (tep.narrow c.free) hL (Fact.out (p := FlagTests.FlagTemplateLaws c.fuel.C))
    (fun _ => θ) (fun _ => θ') (Eventually.of_forall fun _ => near)
  exact distBound.trans_eq (by unfold uMac; ring)

end AbsoluteHodge.Bridge.K1
