module
public import Bridge.PrincipalLift
public import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! On a sufficiently small disk, the nonzero locus is path connected
or empty. This includes disks centered on the deleted locus. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence Analytic Set Topology Filter

theorem disk_patch {D : Set ℂ} (ho : IsOpen D) {V : Set ℂ} {g : ℂ → ℂ}
    (a : AnalyticOnNhd ℂ g D) (zero : ∀ x ∈ D, g x = 0 → x ∈ V)
    (move : ∀ x y, x ∈ V → JoinedIn {z | z ∈ D ∧ g z ≠ 0} x y → y ∈ V)
    (x : ℂ) (hx : x ∈ D) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ (¬ IsMeagre (V ∩ U) → U ⊆ V) := by
  classical
  rcases (a x hx).eventually_eq_zero_or_eventually_ne_zero with z|nz
  · obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) z)
    exact ⟨U,o,m,hU.trans inter_subset_left,fun _ y hy => zero y (hU hy).1 (hU hy).2⟩
  let t : Set ℂ := if g x = 0 then {x}ᶜ else univ
  have small : tᶜ.Countable := by
    unfold t
    split <;> simp
  have near : ∀ᶠ y in 𝓝 x, y ∈ t → g y ≠ 0 := by
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (show {z | g z ≠ 0} ∈ 𝓝[≠] x from nz)]
      with y hy ht
    by_cases e : y = x
    · subst y; exact fun h => by simp [t,h] at ht
    exact hy e
  have hd : 0 < cdim x := by simp [cdim_model]
  obtain ⟨u,hu,sub,_,path⟩ := exists_good_disk hd (inter_mem (ho.mem_nhds hx) near) small
  obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp hu
  refine ⟨U,o,m,fun y hy => (sub (hU hy)).1,?_⟩
  intro big y hy
  by_cases hy' : g y = 0
  · exact zero y (sub (hU hy)).1 hy'
  have ne : ∃ z ∈ V ∩ U, z ≠ x := by
    by_contra! no
    exact big (IsMeagre.mono (s := {x}) (fun z hz => no z hz)
      (IsNowhereDense.isMeagre (by rw [IsNowhereDense,closure_singleton,interior_singleton])))
  obtain ⟨z,⟨hz,hz'⟩,hne⟩ := ne
  have ht : y ∈ t := by
    unfold t
    split
    · exact fun (e : y = x) => hy' (by subst y; assumption)
    · exact mem_univ _
  exact move z y hz ((path.joinedIn z ⟨hU hz',by simp [t,hne]⟩ y ⟨hU hy,ht⟩).mono
    fun _ h => ⟨(sub h.1).1,(sub h.1).2 h.2⟩)

end AbsoluteHodge.Bridge.Disk
