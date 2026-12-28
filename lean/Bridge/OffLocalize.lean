module
public import Bridge.CuspLocalPatch
public import Bridge.CuspSNCPartition

/-! Local extension at every point gives global extension of a smooth
form on an open subset. The various extensions need not agree away
from that subset. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
open TopologicalSpace (Opens)
set_option maxHeartbeats 1650000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [T2Space X] {U : Opens X} {k : ℤ} (β : Form X U)

theorem extend_local_form (loc : ∀ x : X, ∃ V : Opens X, x ∈ V ∧
    ∃ a : Form X V, a.HasDeg k ∧ ∀ y ∈ V, y ∈ U → a.EqAt β y) :
    ∃ Ω : Form X, Ω.HasDeg k ∧ restr (le_top : U ≤ ⊤) Ω = β := by
  obtain ⟨I,fi,V,win,cov⟩ := SNC.finite_windows
    (fun V => ∃ a : Form X V, a.HasDeg k ∧ ∀ y ∈ V, y ∈ U → a.EqAt β y) loc
  obtain ⟨θ,dθ,sθ,one⟩ := SNC.subordinate V cov
  have step (i : I) : ∃ v : Form X, v.HasDeg k ∧
      restr (le_top : U ≤ ⊤) v = restr (le_top : U ≤ ⊤) (θ i) * β := by
    obtain ⟨a,da,ea⟩ := win i
    obtain ⟨K,hc,hk,hs⟩ := sθ i
    obtain ⟨v,dv,sv,ev⟩ := Compact.localize hc hk hs (dθ i) da
    refine ⟨v,dv,(restr_eq_iff _).mpr fun y hy => ?_⟩
    by_cases h : y ∈ V i
    · have e := (restr_eqAt (le_top : V i ≤ ⊤) (θ i) h).trans
        (restr_eqAt (le_top : U ≤ ⊤) (θ i) hy).symm
      exact (ev y).trans (e.mul (ea y h hy))
    · have yn : y ∉ K := fun l => h (hk l)
      have z : (restr (le_top : U ≤ ⊤) (θ i)).ZeroAt y :=
        ((restr_eqAt _ _ hy).trans (hs y yn)).trans eqAt_zero
      have z' := z.mul (EqAt.refl β y)
      rw [zero_mul] at z'
      exact ((sv y yn).trans eqAt_zero).trans z'.symm
  choose v dv ev using step
  refine ⟨∑ i, v i,hasDeg_sum (fun i _ => dv i),?_⟩
  rw [map_sum]
  simp_rw [ev]
  rw [← Finset.sum_mul,← map_sum,one,map_one,one_mul]

#print axioms extend_local_form
end AbsoluteHodge.Bridge.Disk.Shore
