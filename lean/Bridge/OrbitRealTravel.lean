module
public import Bridge.OrbitRealMove
public import Bridge.OrbitRealSlide

/-! The vertical monodromy group in the marked coordinates is constant
on the whole base, even with moving holes and auxiliary section. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

variable {W : Hall} (C : Cage W)

def sites (x : W.Mark) : Option C.holes → ℂ
  | none => W.loc x C.aux
  | some i => W.loc x i.val

theorem sites_cont (i : Option C.holes) : Continuous fun x => sites C x i := by
  cases i with
  | none => exact (Sol.continuous_apply C.aux).comp W.loc.continuous
  | some i => exact (Sol.continuous_apply i.val).comp W.loc.continuous

theorem sites_inj (x : W.Mark) : Function.Injective (sites C x) := by
  have sep (a b : W.A) (h : IsUnit (a-b)) : W.loc x a ≠ W.loc x b := by
    have he := (h.map (W.loc x).toRingHom).ne_zero
    rw [map_sub] at he
    exact sub_ne_zero.mp he
  rintro (_|i) (_|j) e
  · rfl
  · exact (sep _ _ (C.clear _ j.property) e).elim
  · exact (sep _ _ (C.clear _ i.property) e.symm).elim
  · congr 1
    apply Subtype.ext
    by_contra h
    exact sep _ _ (C.sep _ i.property _ j.property h) e

theorem gate_base (x : W.Mark) :
    C.baseHom.pt (C.W.loc (C.gate.lift x)) = W.loc x := by
  rw [gate_loc]
  change (C.baseHom.comp C.originHom).pt _ = _
  rw [C.retract]
  rfl

theorem gate_aux (x : W.Mark) :
    C.W.loc (C.gate.lift x) C.w = sites C x none := by
  rw [gate_loc]
  change W.loc x (C.originHom.ψ C.w) = _
  rw [C.originHom_w]
  rfl

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : ArithmeticSystem p C.W ι)

theorem move_orbit (x : W.Mark) {r : ℝ} (hr : 0 < r) (hs : Separate (sites C x) r)
    (f : C(↑I,W.Mark)) (hf : ∀ t, Close (sites C x) (sites C (f t)) r)
    {g : GL ι ℚ} (h : C.Orbit V (C.gate.lift (f 0)) g) :
    C.Orbit V (C.gate.lift (f 1)) g := by
  obtain ⟨u,e,γ,rfl,hγ⟩ := Cage.orbit_iff_mark.mp h
  let z (i : I) := C.W.loc (γ i) C.w
  let a (q : I × I) := movePoints (sites C x) (sites C (f 0)) (sites C (f q.2)) r (z q.1)
  have ha : Continuous a :=
    movePoints_cont (f := fun q : I × I => sites C (f q.2))
      (fun j => (sites_cont C j).comp (f.continuous.comp continuous_snd))
      ((Sol.continuous_apply (show C.W.A from C.w)).comp
        (C.W.loc.continuous.comp (γ.continuous.comp continuous_fst)))
  have away (q : I × I) (k) (hk : k ∈ C.holes) : a q ≠ W.loc (f q.2) k := by
    refine movePoints_avoids (i := some ⟨k,hk⟩) hr hs (hf 0) (hf q.2) ?_
    have h0 := C.pt_clear (C.W.loc (γ q.1)) k hk
    rw [hγ q.1,gate_base] at h0
    exact h0
  let H : C(↑I × ↑I,C.W.Pt) := ⟨fun q => C.pt (W.loc (f q.2)) (a q) (away q),
    C.continuous_pt (W.loc.continuous.comp (f.continuous.comp continuous_snd)) ha⟩
  have hb (i t : I) : C.baseHom.pt (H (i,t)) = W.loc (f t) := C.ptBase _ _ (away (i,t))
  have hw (i t : I) : H (i,t) C.w = a (i,t) := C.ptW _ _ (away (i,t))
  have edge (i : I) (hi : z i = sites C (f 0) none) (t : I) :
      H (i,t) = C.W.loc (C.gate.lift (f t)) := by
    refine C.pt_ext ((hb i t).trans (gate_base C _).symm) ?_
    rw [hw,gate_aux]
    change movePoints _ _ _ _ (z i) = _
    rw [hi,movePoints_fixes hr hs (hf 0)]
  refine slide_orbit V (C.gate.lift.comp f) e γ H (edge 0 ?_) (edge 1 ?_) ?_ ?_
  · unfold z
    rw [γ.source,gate_aux]
  · unfold z
    rw [γ.target,e,gate_aux]
  · intro i
    apply C.pt_ext
    · rw [hb,hγ,gate_base]
    · rw [hw]
      exact movePoints_self .. 
  · intro i
    exact (hb i 1).trans (gate_base C _).symm

theorem orbit_along_gate (g : GL ι ℚ) (x y : W.Mark) :
    C.Orbit V (C.gate.lift x) g ↔ C.Orbit V (C.gate.lift y) g := by
  let P (z : W.Mark) := C.Orbit V (C.gate.lift z) g
  have hc : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨r,hr,hs⟩ := separate_exists (sites_inj C t)
    let U := {z | Close (sites C t) (sites C z) r}
    have hu : U ∈ 𝓝 t := eventually_all.mpr fun i =>
      (sites_cont C i).continuousAt (Metric.ball_mem_nhds _ hr)
    have step (a b : W.Mark) (h : JoinedIn U a b) (ha : P a) : P b := by
      have hv := move_orbit C V t hr hs h.somePath.toContinuousMap h.somePath_mem (g := g)
      change P (h.somePath 0) → P (h.somePath 1) at hv
      rw [h.somePath.source,h.somePath.target] at hv
      exact hv ha
    filter_upwards [pathComponentIn_mem_nhds hu] with z hz
    exact propext ⟨step z t (JoinedIn.symm hz),step t z hz⟩
  exact iff_of_eq (hc.apply_eq_of_preconnectedSpace x y)

end AbsoluteHodge.Bridge.Disk
