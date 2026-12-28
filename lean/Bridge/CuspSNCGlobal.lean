module
public import Bridge.CuspSNCPiece
public import Bridge.CuspSNCPartition

/-! A family of global representatives differing by exact forms,
with uniform smallness on a power-sized neighborhood of the entire
normal crossing divisor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
open TopologicalSpace (Opens)
set_option maxHeartbeats 3700000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [T2Space X] [CompactSpace X] [HasBump X]
    (P : LogPole X) {γ : Form X} {k : ℤ}

theorem correct (hp : HasEquation P.r) (hg : γ.HasDeg k)
    (A : ∀ x, P.r x = 0 → ∃ (I : Type) (_ : Fintype I) (n : ℕ)
      (e : Chart X (Block I n)), x ∈ e.source ∧ Adapted P γ e) :
    ∃ h : ℝ → Form X, (∀ u, (h u).HasDeg k) ∧ (∀ u, d (h u) = d γ) ∧ Small P h := by
  classical
  let G : Opens X → Prop := fun U => ∀ (θ : Form X), θ.HasDeg 0 →
    ∀ S : Set X, IsClosed S → S ⊆ U → θ.SupportedIn S →
    ∃ v : ℝ → Form X, (∀ u, (v u).HasDeg (k-1)) ∧ Small P (fun u => θ * γ + d (v u))
  have all (x : X) : ∃ U : Opens X, x ∈ U ∧ G U := by
    by_cases hx : P.r x = 0
    · obtain ⟨I,fi,n,e,he,ad⟩ := A x hx
      obtain ⟨W,hW⟩ := exists_window (blockMotion I n) e he
      exact ⟨W.U,hW,fun _ ht _ hc hs supp => piece P W ad hp hg ht hc hs supp⟩
    · refine ⟨P.U,(P.open_iff _).mpr hx,?_⟩
      intro θ ht S hc hs supp
      refine ⟨fun _ => 0,fun _ => hasDeg_zero _,small_zero_germ ?_⟩
      intro y hy
      have no : y ∉ S := fun h => (P.open_iff y).mp (hs h) hy
      filter_upwards [hc.isOpen_compl.eventually_mem no] with z hz
      intro u
      simpa only [ZeroAt,map_zero,add_zero,zero_mul] using (supp z hz).mul (EqAt.refl γ z)
  obtain ⟨I,fi,U,gu,cov⟩ := finite_windows G all
  obtain ⟨θ,dt,ts,sum⟩ := subordinate U cov
  have step (i : I) : ∃ v : ℝ → Form X, (∀ u, (v u).HasDeg (k-1)) ∧
      Small P (fun u => θ i * γ + d (v u)) := by
    obtain ⟨S,hc,hs,supp⟩ := ts i
    exact gu i (θ i) (dt i) S hc hs supp
  choose v hv sv using step
  refine ⟨fun u => ∑ i, (θ i * γ + d (v i u)),fun u => hasDeg_sum (fun i _ => ?_),
    fun u => ?_,small_sum Finset.univ (fun i u => θ i * γ + d (v i u)) sv⟩
  · exact (show (θ i * γ).HasDeg k by simpa only [zero_add] using (dt i).mul hg).add
      (by simpa only [sub_add_cancel] using (hv i u).d)
  · change d (∑ i, (θ i * γ + d (v i u))) = d γ
    rw [Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul,map_add,map_sum]
    simp only [d_d,Finset.sum_const_zero,add_zero]

#print axioms correct
end AbsoluteHodge.Bridge.Disk.Shore.SNC
