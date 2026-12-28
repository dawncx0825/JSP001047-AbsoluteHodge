module

public import Geometry.Slices
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IThin
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Local equations for the marked Hodge class and its coordinate slices.
The graph of the varying filtration in a fixed flag chart is holomorphic,
although its orthogonal projector need only be real analytic. -/

@[expose] public section
namespace AbsoluteHodge
open Filter Topology Set OAI.NumberTheory.Transcendence
open MumfordTate.Spec MumfordTate.Spec.Patch MumfordTate.H.VHS Curves

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : baseOpen f}
    {n : Type} [DecidableEq n] [Fintype n]
    (X : Obs a n) (K : Type) [Field K] [Algebra K ℂ]

/-- The arithmetic input on a single branch. All frozen coordinates are
over K. No conclusion is assumed at nonisolated points. -/
def IsolatedHodge : Prop :=
  ∀ (x : baseOpen f) (γ : πpath a x) (v : n → ℂ),
    (∀ j, ∃ m : ℤ, (m : ℂ) = v j) → v ∈ X.F x γ 0 →
    ∀ (F : (Fin r → ℂ) → Filtration n),
    Continues (fun y => X.F y) γ (fun z => F z.val) →
    ∀ I : Finset (Fin r), (∀ j ∈ I, x.val j ∈ range (algebraMap K ℂ)) →
    Analytic.Iso (sliceAt {y | v ∈ F y 0} I x.val) x.val →
    ∀ j, x.val j ∈ range (algebraMap K ℂ)

theorem marked_equations (x : baseOpen f) (γ : πpath a x) (v : n → ℂ) :
    ∃ (F : (Fin r → ℂ) → Filtration n) (g : (Fin r → ℂ) → n → ℂ),
      Continues (fun y => X.F y) γ (fun z => F z.val) ∧ AnalyticAt ℂ g x.val ∧
      ∀ᶠ z in 𝓝 x.val, (v ∈ F z 0 ↔ g z = 0) := by
  classical
  have hU : IsOpen (baseOpen f) := isOpen_ne_fun f.continuous_eval continuous_const
  have := hU.locallyPathConnectedSpace
  obtain ⟨F,hF,h⟩ := X.branch γ
  have pos : ∀ᶠ z in 𝓝 x.val, X.B.Positive (F z) := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq, eventually_map]
    filter_upwards [h.exists_eventually] with z hz
    obtain ⟨δ,hδ⟩ := hz
    rw [hδ.self]
    exact (X.pure ..).positive
  let G z := if hz : X.B.Positive (F z) then hz.flag else pos.self_of_nhds.flag
  have e : F =ᶠ[𝓝 x.val] fun z => (G z).fil := by
    filter_upwards [pos] with z hz
    dsimp only [G]; rw [dite_eq_left hz]; rfl
  let B := G x.val
  have hG := hF.congr e
  have hg := hG.analyticAt_graph (B.mem_hood) 0
  refine ⟨F,fun z => B.graph (G z) 0 v - v,h,?_,?_⟩
  · exact (((ContinuousLinearMap.apply ℂ (n → ℂ) v).analyticAt _).comp hg).sub analyticAt_const
  · filter_upwards [hG.continuousAt.eventually B.hood_mem_nhds,e] with z hz he
    rw [he,sub_eq_zero]
    exact ⟨Flag.graph_eq hz,fun h => h ▸ B.graph_mem (G z) 0 v⟩

theorem marked_slices (ha : IsolatedHodge X K) (b : ℝ) :
    MarkedSlices K (X.level b) := by
  classical
  have hU : IsOpen (baseOpen f) := isOpen_ne_fun f.continuous_eval continuous_const
  have := hU.locallyPathConnectedSpace
  rintro x ⟨hx,γ,v,hv,h⟩ I hI U hu hxu
  let x' : baseOpen f := ⟨x,hx⟩
  obtain ⟨F,g,hc,hg,he⟩ := marked_equations X x' γ v
  have hcont : ∀ᶠ z in 𝓝 x, ∃ hz : z ∈ baseOpen f, ∃ δ : πpath a ⟨z,hz⟩,
      Continues (fun y => X.F y) δ (fun w => F w.val) := by
    change ∀ᶠ z in 𝓝 x'.val, _
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq, eventually_map]
    filter_upwards [hc.exists_eventually] with z hz
    obtain ⟨δ,hδ⟩ := hz
    exact ⟨z.prop,γ.trans δ,hδ⟩
  obtain ⟨W,hW,hw,hxw⟩ := mem_nhds_iff.mp
    ((hcont.and he).and (hg.eventually_analyticAt.and (hu.eventually_mem hxu)))
  let T := W ∩ sliceAt {y | v ∈ F y 0} I x
  have heq (z) (hz : z ∈ W) : z ∈ T ↔ g z = 0 ∧ ∀ j ∈ I, z j = x j :=
    and_iff_right hz |>.trans (and_congr_left' (hW hz).1.2)
  refine ⟨T,?_,⟨x,hxw,?_,fun _ _ => rfl⟩,?_,?_⟩
  · rintro y ⟨hy,hfy,hiy⟩
    obtain ⟨hy',δ,hδ⟩ := (hW hy).1.1
    exact ⟨(hW hy).2.2,⟨hy',δ,v,hv,hδ.self ▸ hfy⟩,hiy⟩
  · change v ∈ F x'.val 0
    rw [hc.self]
    exact h
  · rintro y ⟨hy,_⟩
    let eqn : n ⊕ ↥I → (Fin r → ℂ) → ℂ := Sum.elim (fun j z => g z j) (fun j z => z j.val - x j.val)
    refine ⟨n ⊕ ↥I,inferInstance,eqn,?_,?_⟩
    · rintro (j|j)
      · exact ((ContinuousLinearMap.proj j : (n → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hW hy).2.1
      · exact ((ContinuousLinearMap.proj j.val : (Fin r → ℂ) →L[ℂ] ℂ).analyticAt _).sub analyticAt_const
    · filter_upwards [hw.mem_nhds hy] with z hz
      rw [heq z hz]
      simp [eqn,Sum.forall,funext_iff,sub_eq_zero]
  · rintro y ⟨hy,hfy,hiy⟩ hIso
    obtain ⟨hy',δ,hδ⟩ := (hW hy).1.1
    refine ha ⟨y,hy'⟩ δ v hv.integral (hδ.self ▸ hfy) F hδ I (fun i hi => ?_) ?_
    · change y i ∈ _
      rw [hiy i hi]
      exact hI i hi
    · filter_upwards [hw.mem_nhds hy,hIso] with z hz hzi hzs
      exact hzi ⟨hz,hzs.1,fun i hi => (hzs.2 i hi).trans (hiy i hi)⟩

end AbsoluteHodge
