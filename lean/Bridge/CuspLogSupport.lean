module
public import Bridge.CuspLogCut
public import Bridge.CuspCompactSupport

/-! Cutoffs with controlled support for arbitrary neighborhoods. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.LogPole
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
set_option maxHeartbeats 2100000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    (P : LogPole X) {R ε : ℝ} (L : LogProfile R ε) {S t : Set X}

def cutoff : Form X := 1 - P.g L

theorem cutoff_degree : (P.cutoff L).HasDeg 0 := hasDeg_one.sub (P.g_degree L)

theorem d_cutoff : d (P.cutoff L) = -d (P.g L) := by
  rw [cutoff,map_sub,d_one,zero_sub]

theorem one_at {x} (hx : P.r x ≤ L.δ) : (P.cutoff L).EqAt (1 : Form X) x := by
  simpa only [cutoff,sub_zero] using (EqAt.refl (1 : Form X) x).sub (P.g_support L hx)

theorem one_near (zero : ∀ x ∈ S, P.r x = 0) :
    ∀ᶠ x in 𝓝ˢ S, (P.cutoff L).EqAt (1 : Form X) x := by
  refine mem_nhdsSet_iff_exists.mpr ⟨{x | P.r x < L.δ},
    isOpen_lt P.continuous continuous_const,fun x hx => (zero x hx).trans_lt L.small,
    fun x hx => P.one_at L (le_of_lt hx)⟩

theorem supported (h : ∀ x ∉ t, R ≤ P.r x) : (P.cutoff L).SupportedIn t := by
  intro x hx
  simpa only [cutoff,sub_self] using (EqAt.refl (1 : Form X) x).sub (P.g_outer L (h x hx))

theorem outer_exists [CompactSpace X] (zero : ∀ x, P.r x = 0 ↔ x ∈ S)
    (ht : t ∈ 𝓝ˢ S) : ∃ R : ℝ, 0 < R ∧ ∀ x ∉ t, R ≤ P.r x := by
  obtain ⟨u,uo,su,ut⟩ := mem_nhdsSet_iff_exists.mp ht
  by_cases hu : uᶜ.Nonempty
  · obtain ⟨x,hx,hm⟩ := uo.isClosed_compl.isCompact.exists_isMinOn hu P.continuous.continuousOn
    exact ⟨P.r x,(P.nn x).lt_of_ne (fun e => hx (su ((zero x).mp e.symm))),
      fun y hy => hm (show y ∈ uᶜ from fun h => hy (ut h))⟩
  · exact ⟨1,one_pos,fun y hy => False.elim (hu ⟨y,fun h => hy (ut h)⟩)⟩

#print axioms outer_exists
#print axioms one_near
end AbsoluteHodge.Bridge.Disk.Shore.LogPole
