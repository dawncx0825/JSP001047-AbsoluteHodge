module
public import Bridge.CuspMovingSeed
public import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates

/-! A rational map between horizontal filtrations preserves a given
step everywhere if it does so at the injective complex points. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {H : Hall}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : HodgeSystem p H I} {A : HodgeSystem p H J}

theorem dense_flag (hx : X.Horizontal) (ha : A.Horizontal) (B : Matrix J I ℂ)
    (j : ℤ) (test : ∀ x, Function.Injective (H.loc x) →
      ((X.fiber x).F j).map B.mulVecLin ≤ (A.fiber x).F j)
    (s : H.Mark) : ((X.fiber s).F j).map B.mulVecLin ≤ (A.fiber s).F j := by
  obtain ⟨n,t,g,hg,he⟩ := exists_portal s
  let c := view t s
  obtain ⟨u,an,ue,_,mu⟩ := (hx g c hg.glass.cont hg.glass.hol).hasAnalyticTrivialization j
  obtain ⟨v,_,ve,bn,mv⟩ := (ha g c hg.glass.cont hg.glass.hol).hasAnalyticTrivialization j
  have eq : ∀ᶠ x in 𝓝 s, g (view t x) = x := he ▸ hg.target
  rintro _ ⟨y,hy,rfl⟩
  let L := B.mulVecLin.toContinuousLinearMap
  let f (x : Fin n → ℂ) := Ring.inverse (v x) (L (u x y))
  have hf : ContinuousAt f c :=
    bn.continuousAt.clm_apply (L.continuous.continuousAt.comp
      (an.continuousAt.clm_apply continuousAt_const))
  have lim : Tendsto (fun x => f (view t x)) (𝓝 s) (𝓝 (B.mulVecLin y)) := by
    have e : f c = B.mulVecLin y := by simp [f,ue,ve,L]
    rw [← e]
    exact hf.tendsto.comp ((continuous_view t).tendsto s)
  have often : ∃ᶠ x in 𝓝 s, Function.Injective (H.loc x) :=
    mem_closure_iff_frequently.mp (H.dense_loc_injective s)
  apply (A.fiber s).F j |>.closed_of_finiteDimensional |>.mem_of_frequently_of_tendsto _ lim
  have m := ((continuous_view t).tendsto s).eventually (mu.and mv)
  apply (often.and_eventually (eq.and m)).mono
  rintro x ⟨inj,ex,⟨_,eu⟩,iv,ev⟩
  change ((X.fiber (g c)).F j).map _ = (X.fiber (g (view t x))).F j at eu
  change ((A.fiber (g c)).F j).map _ = (A.fiber (g (view t x))).F j at ev
  rw [show g c = s from he,ex] at eu ev
  have h : L (u (view t x) y) ∈ (A.fiber x).F j :=
    test x inj ⟨_,eu ▸ (show u (view t x) y ∈ ((X.fiber s).F j).map
      (u (view t x)).toLinearMap from ⟨y,hy,rfl⟩),rfl⟩
  rw [← ev] at h
  obtain ⟨a,ha,ea⟩ := h
  change v (view t x) a = L (u (view t x) y) at ea
  change Ring.inverse (v (view t x)) (L (u (view t x) y)) ∈ _
  rw [← ea]
  exact (show Ring.inverse (v (view t x)) (v (view t x) a) = a from
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ iv) a).symm ▸ ha

#print axioms dense_flag
end AbsoluteHodge.Bridge.Disk.Shore
