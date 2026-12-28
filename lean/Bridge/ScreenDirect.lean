module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.WeakOrbit

/-! Pass from clustered marked points directly to returning branch points.
This removes the need for LevelReduction when deriving FullAt from WeakAt. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter HodgeBounds MarkedSystems ArithmeticOrbits OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates _root_.Topology

variable {H : Hall} {I J ι : Type} {n : J → Type}

theorem MarkedOrbitBranch.Clusters.returns {u : Ultrafilter ι} {b : ι → MarkedOrbitBranch H I}
    (h : MarkedOrbitBranch.Clusters u b) : Branch.Returns u (fun i => (b i).toBranch) := by
  intro V hV
  rw [← H.loc_zero] at hV
  refine (h _ ((H.loc.continuous.tendsto H.zero) hV)).mono ?_
  intro i hi j σ hσ
  let p : Pick (b i).leaf j := ⟨σ,hσ⟩
  change (b i).toBranch.returnPt p.has ∈ V
  rw [← (b i).loc_y p]
  exact hi p

variable [Digit] [Arena.Facts] [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]

theorem WeakAt.fullDirect {u : Ultrafilter ℕ} {want : Prop} {η : ℝ → ℝ}
    {V : ∀ j, Screen H (n j)} {N : ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (h : WeakAt u want η V N) : FullAt u want η V N := by
  intro I _ _ α lo hi w τ _ v hv
  refine ⟨Set.univ,univ_mem,0,?_⟩
  intro S k b sch D _ q meas
  have cluster : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun _ h' => (sch.cluster _ h').filter_mono hu
  refine h sch.ultra sch.scale w ?_ cluster q meas
  exact blade_of_m1 k _ (MarkedOrbitBranch.Clusters.returns cluster) v hv
    (Eventually.of_forall sch.price)

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open Filter MarkedSystems SchwarzBounds _root_.Topology
attribute [local instance] binary
variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I] [Arena.Facts] {Y : Screen H I}

theorem WeakComparisonData.fullDirect (h : WeakComparisonData Y) : FullComparisonData Y where
  continuous := h.continuous
  fits := h.fits
  effective := h.effective
  compares := by
    obtain ⟨u,hu,η,c⟩ := h.compares
    exact ⟨u,hu,η,c.mono fun _ h => h.fullDirect hu⟩

theorem Luminous.fullDirect (h : Luminous Y) : FullComparisonData Y := by
  obtain ⟨η,cmp⟩ := h.compares
  let u := Ultrafilter.of (atTop : Filter ℕ)
  exact WeakComparisonData.fullDirect ⟨h.continuous,h.fits,h.effective,u,
    Ultrafilter.of_le _,η, Compares.weak cmp u False⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
