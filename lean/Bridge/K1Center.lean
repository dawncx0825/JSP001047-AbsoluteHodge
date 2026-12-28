module
public import Bridge.K1Uniform

/-! The sector stays in a compact region. Nonzero holes have a
uniform positive lower bound there. On the moving base only finitely
many regular functions are needed, each bounded at the limit point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Filter Topology
variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι} {a : ι → Hour V I}
    {m : Stage V} {norm : Bool}

lemma hole_at {a : Hour V I} (ad : a.AdmissibleStage m) {i : I} (p : a.Choice i)
    (j : V.J) (d : (V.f j).C.holes) :
    p.σ (a.b d.val) = (V.f j).hole d (a.stop p).t := by
  obtain ⟨g,D,tr⟩ := ad.track p
  have h := tr.lands 0 (by simpa using m.size_pos)
  rw [ad.zero] at h
  exact congrArg (fun f : V.A →+* ℂ => f d.val) tr.start.symm |>.trans
    ((tr.shown j).hole d _ h)

private lemma holes_bound (m : Stage V) :
    ∀ᶠ M : ℝ in atTop, ∀ j : V.J, ∀ d : (V.f j).C.holes, d.val ≠ 0 →
      ∀ x ∈ m.S, 1 ≤ M * ‖(V.f j).hole d x‖ := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
  by_cases hd : d.val = 0
  · exact Eventually.of_forall fun _ h => (h hd).elim
  have nz (x : V.T) : (V.f j).hole d x ≠ 0 := ((V.f j).centered d x).not.mpr hd
  obtain ⟨B,hb⟩ := m.compact.exists_bound_of_continuousOn
    (((V.f j).cont d).inv₀ nz).continuousOn
  filter_upwards [eventually_ge_atTop B] with M hM _ x hx
  rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (nz x)),← norm_inv]
  exact (hb x hx).trans hM

private lemma base_bound (ctrl : ControlledChoices a u m norm) (T : Finset V.A) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n in u, ∀ i (p : (a n).Choice i),
      V.sheet ≠ none → ∀ x ∈ T, ‖p.σ ((a n).b x)‖ ≤ M := by
  cases norm with
  | false =>
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ hn =>
      (hn (ctrl.h rfl).sheet).elim
  | true =>
    obtain ⟨t,g,_,cont,_,gather,s,_,joint⟩ := (ctrl.k rfl).chart
    have bnd : ∀ᶠ M : ℝ in atTop, ∀ x ∈ T, ∀ᶠ y in 𝓝 t, ‖g y x‖ ≤ M := by
      apply (eventually_all_finset T).mpr
      intro x _
      filter_upwards [eventually_gt_atTop ‖g t x‖] with M hm
      exact ((cont x).norm.eventually (gt_mem_nhds hm)).mono fun _ h => h.le
    filter_upwards [bnd] with M hM
    have ok := (eventually_all_finset T).mpr hM
    filter_upwards [gather _ ok,joint] with n hn hj i p _ x hx
    have v := hn p
    exact (congrArg (fun f : V.A →+* ℂ => ‖f x‖) (hj p).2.1).ge.trans (v x hx)

lemma center_bound (ctrl : ControlledChoices a u m norm) (T : Finset V.A) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n in u, ∀ i (p : (a n).Choice i), Center (a n) T M p.σ := by
  filter_upwards [base_bound ctrl T,holes_bound m,eventually_ge_atTop m.B] with M base holes le
  filter_upwards [ctrl.stage,base] with n ad hb i p
  refine ⟨fun j r => (ad.bd p j r).trans (pow_le_pow_left₀ m.bound.le le r),?_,hb i p⟩
  intro j d hd ne
  rw [hole_at ad p j ⟨d,hd⟩]
  exact holes j ⟨d,hd⟩ ne _ (ad.gathered p)

end AbsoluteHodge.Bridge.K1
