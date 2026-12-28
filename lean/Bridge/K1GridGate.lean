module
public import Bridge.K1BuiltMesh
public import Bridge.K1GridTarget

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

open Metric Set

lemma inside (b : PairedAnnuli) : interior b.shell ⊆ b.domain := by
  intro z hz
  have lo : b.shell ⊆ (ball (0 : ℂ) b.low)ᶜ := fun w hw =>
    fun e => (not_lt_of_ge (b.mem_shell.mp hw).1) (mem_ball_zero_iff.mp e)
  have h := interior_mono lo hz
  have k := interior_mono b.shell_subset hz
  rw [interior_compl,closure_ball _ b.low_pos.ne'] at h
  rw [interior_closedBall _ b.high_pos.ne'] at k
  exact b.mem_domain.mpr ⟨lt_of_not_ge (fun e => h (mem_closedBall_zero_iff.mpr e)),
    mem_ball_zero_iff.mp k⟩

variable {D : Console F X} (v : D.Valid b)

lemma through_gate (r : Bool)
    {f : ∀ z : F.ι → ℂ, (∀ i, z i ∈ b.shell) → I → Hall F.C X}
    (h : Built b F f) :
    Built b F (fun z hz t => run ((v.polished r).eval z hz) (f z hz t)) := by
  obtain ⟨P,hP⟩ := h
  let M := fun i z => (D.u r i z).val
  have surj : ∀ i z, Surj (M i z) := fun i z =>
    Matrix.mulVec_surjective_iff_isUnit.mpr (D.u r i z).isUnit
  have reg : ∀ i, Entries b (M i) := fun i j l =>
    ⟨(v.polished r).cont i j l,((v.polished r).hol i j l).mono (inside b)⟩
  refine ⟨P.post M surj reg,?_⟩
  intro z hz t ht
  rw [Panel.post_value,hP z hz t ht,Hall.val_run,Twist.move,AmbientLattice.rescale_self]
  rfl

theorem prepared (p : ℕ) (δ : ℝ) (r : Bool) :
    Built b F (gridPoint v p δ r) := by
  have ho : (hallO F.C X).val.Strict := (good_zeroPt F.C X).strict
  have hi : (D.input r).x.val.Strict := ⟨_,(v.good r).realizes.symm⟩
  exact through_gate v r (build_mesh p δ _ _ ho hi)

theorem two_sides (p : ℕ) (δ : ℝ) (r : Bool) (s : ℝ) :
    ∃ P : Panel F X b, ∀ z (hz : ∀ i, z i ∈ b.shell) (t : I), (∀ i, b.depth (z i) = t) →
      Tendsto (fun i => P.cost i (z i)) F.b.U
        (𝓝 (gridVolume v p δ r z hz t ((t:ℝ)*s+(1-(t:ℝ))*b.slip D.A))) := by
  obtain ⟨P,hP⟩ := ((prepared v p δ (!r)).affine (-b.slip D.A) (b.slip D.A - s)).join
    (prepared v p δ r)
  refine ⟨P,?_⟩
  intro z hz t ht
  unfold gridVolume
  rw [show -((t:ℝ)*s+(1-(t:ℝ))*b.slip D.A) =
    -b.slip D.A + (b.slip D.A - s) * (t:ℝ) by ring]
  exact P.limit z _ (hP z hz t ht)

#print axioms two_sides
end AbsoluteHodge.Bridge.K1.Grid
