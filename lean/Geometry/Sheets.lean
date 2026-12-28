module

public import Geometry.Marked
public import Geometry.Escape

/-! Isolated points from a fixed part on approximating sheets.
The geometric input here concerns paths and a flat splitting, with no
assumption that any Hodge locus or any isolated point is algebraic. -/

@[expose] public section
namespace AbsoluteHodge
open Set Filter Topology Metric OAI.NumberTheory.Transcendence
open MumfordTate.Spec MumfordTate.Spec.Patch MumfordTate.H.VHS Curves

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : baseOpen f}
    {n : Type} [DecidableEq n] [Fintype n]
    (X : Obs a n) (K : Type) [Field K] [Algebra K ℂ]

/-- A single splitting of v into the filtration step and its orthogonal
complement stays valid until the path leaves the chosen chart ball. -/
def FlatSplit (F : (Fin r → ℂ) → Filtration n) (v : n → ℂ)
    (p : ℝ → Fin r → ℂ) (x : Fin r → ℂ) (R : ℝ) : Prop :=
  ∃ w : n → ℂ, ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) t, p s ∈ closedBall x R) →
    w ∈ F (p t) 0 ∧ ∀ u ∈ F (p t) 0, X.B.model.h u w = X.B.model.h u v

def FixedSheets : Prop :=
  ∀ (x : baseOpen f) (γ : πpath a x) (v : n → ℂ),
    (∀ j, ∃ m : ℤ, (m : ℂ) = v j) → v ∈ X.F x γ 0 →
    ∀ (F : (Fin r → ℂ) → Filtration n),
    Continues (fun y => X.F y) γ (fun z => F z.val) →
    ∀ I : Finset (Fin r), (∀ j ∈ I, x.val j ∈ range (algebraMap K ℂ)) →
    (¬ ∀ j, x.val j ∈ range (algebraMap K ℂ)) →
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ᶠ y in 𝓝 x.val, ∃ p : ℝ → Fin r → ℂ,
      Continuous p ∧ p 0 = y ∧ R < dist (p 1) x.val ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ I, p t i = x.val i) ∧ FlatSplit X F v p x.val R

theorem marked_projection (x : baseOpen f) (γ : πpath a x) (v : n → ℂ)
    (F : (Fin r → ℂ) → Filtration n)
    (hc : Continues (fun y => X.F y) γ (fun z => F z.val)) :
    ∃ G : (Fin r → ℂ) → Flag X.B.model, ∀ᶠ z in 𝓝 x.val,
      (G z).fil = F z ∧ ContinuousAt (fun y => (G y).P 0 v) z := by
  classical
  have hU : IsOpen (baseOpen f) := isOpen_ne_fun f.continuous_eval continuous_const
  have := hU.locallyPathConnectedSpace
  obtain ⟨A,hA,h⟩ := X.branch γ
  have pos : ∀ᶠ z in 𝓝 x.val, X.B.Positive (A z) := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq, eventually_map]
    filter_upwards [h.exists_eventually] with z hz
    obtain ⟨δ,hδ⟩ := hz
    rw [hδ.self]
    exact (X.pure ..).positive
  let G z := if hz : X.B.Positive (A z) then hz.flag else pos.self_of_nhds.flag
  have e : A =ᶠ[𝓝 x.val] fun z => (G z).fil := by
    filter_upwards [pos] with z hz
    dsimp only [G]; rw [dite_eq_left hz]; rfl
  have ef : A =ᶠ[𝓝 x.val] F := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact h.unique hc
  refine ⟨G,?_⟩
  filter_upwards [e.symm.trans ef,((hA.congr e).analyticAt_P 0).eventually_analyticAt] with z hz ha
  exact ⟨hz,ha.continuousAt.clm_apply continuousAt_const⟩

theorem isolated_of_sheets (hs : FixedSheets X K) : IsolatedHodge X K := by
  classical
  intro x γ v hv hx F hc I hI hi
  by_contra hn
  obtain ⟨G,hG⟩ := marked_projection X x γ v F hc
  let g := fun z => (G z).P 0 v
  let C := {z : Fin r → ℂ | ∀ i ∈ I, z i = x.val i}
  have hC : IsClosed C := by
    simp only [C,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have he : g x.val = v := (G x.val).P_eq (by rw [hG.self_of_nhds.1,hc.self]; exact hx)
  have iso : ∀ᶠ z in 𝓝 x.val, z ∈ C ∩ {y | g y = g x.val} → z = x.val := by
    filter_upwards [hG,hi] with z hz hzi h
    refine hzi ⟨?_,h.1⟩
    change v ∈ F z 0
    rw [← hz.1]
    exact ((G z).mem_iff v).mpr (Eq.trans h.2 he)
  have hb := Analytic.boundary_exclusion hC (g := g) (hG.mono fun _ h => h.2) iso
  obtain ⟨D,hD,hd⟩ := nhds_basis_closedBall.mem_iff.mp hG
  obtain ⟨R,⟨⟨hR,hRD⟩,hr⟩,hy⟩ := ((Eventually.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hD)) hb).and
    (hs x γ v hv hx F hc I hI hn)).exists
  obtain ⟨y,⟨p,hp,h0,h1,hfix,w,hw⟩,hne,hy0⟩ :=
    (hy.and_eventually (hr.and (eventually_mem_set.mpr (ball_mem_nhds x.val hR)))).exists
  have start : dist (p 0) x.val < R := by rw [h0]; exact hy0
  obtain ⟨t,ht,htR,htp⟩ := Analytic.first_exit hp start h1
  have const (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) : g (p u) = w := by
    have sub : ∀ s ∈ Icc (0 : ℝ) u, p s ∈ closedBall x.val R :=
      fun s h => htp s ⟨h.1,h.2.trans hu.2⟩
    obtain ⟨hwf,hwo⟩ := hw u ⟨hu.1,hu.2.trans ht.2⟩ sub
    have eq := (hd (closedBall_subset_closedBall hRD (htp u hu))).1
    rw [← eq] at hwf hwo
    exact (G (p u)).eq_of_h ((G (p u)).P_mem _ _) hwf
      fun b h => ((G (p u)).h_P v h).trans (hwo b h).symm
  apply hne (p t) ⟨hfix t ht,mem_sphere.mpr htR⟩
  rw [← h0,const _ ⟨ht.1,le_rfl⟩,const _ ⟨le_rfl,ht.1⟩]

end AbsoluteHodge
