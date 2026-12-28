module
public import Bridge.CuspHarmonic
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolarProof
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarProof

/-! The error bound uses an arbitrary smooth approximant of high
holomorphic degree, which need not be closed. The resulting Betti
class is in the actual Hodge filtration of the projective fibre. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence
open Analytic Form Kahler Betti Geo Groups MumfordTate Cell
open AlgebraicGeometry TopologicalSpace
set_option maxHeartbeats 2200000
variable [DrCmp] [Mixed] [SmoothResolution] [FilteredComparison] [AnRegular]
    {k : Type} [Field k] {s : k →+* ℂ} {X : SchFT k}
    [Smooth X.π] [IsProjective X.π]
    [CManifold (X.pt (Sp.pt s))] [CompactSpace (X.pt (Sp.pt s))]
    [MetrizableSpace (X.pt (Sp.pt s))] {p i : ℤ}
local notation "Y₀" => X.pt (Sp.pt s)

theorem projected_betti_error (τ : KForm Y₀) (α β : Form Y₀)
    (da : α.HasDeg i) (ca : d α = 0) (db : β.HasDeg i) (fb : IsFil β p) :
    ∃ v ∈ (single X).F s i p,
      let z := (τ.bettiIso i).symm (drIso Y₀ i (cls i α) - singleB (Sp.pt s) ℂ i X v)
      (τ.metric z.val z.val).re ≤ (τ.metric (α - β) (α - β)).re := by
  let a : τ.harm i := ⟨τ.P α, τ.mem_harm.mpr ⟨τ.P_deg da,τ.P_mem _⟩⟩
  let b : τ.harm i := ⟨τ.P β, τ.mem_harm.mpr ⟨τ.P_deg db,τ.P_mem _⟩⟩
  let e := singleB (Sp.pt s) ℂ i X
  refine ⟨e.symm (τ.bettiIso i b),?_,?_⟩
  · apply Cell.mem_F_of_integralClass (project_filtered τ fb) (τ.harm_closed b)
    rw [show singleB (Sp.pt s) ℂ i X = e by rfl, e.apply_symm_apply, τ.bettiIso_apply]
    exact restrictSmooth_drIso_cls _ (τ.harm_closed b)
  · have ha : drIso Y₀ i (cls i α) = τ.bettiIso i a := by
      rw [τ.bettiIso_apply]
      exact congrArg _ (τ.cls_P i ca).symm
    dsimp only
    rw [show singleB (Sp.pt s) ℂ i X = e by rfl, e.apply_symm_apply, ha,
      ←map_sub, LinearEquiv.symm_apply_apply]
    exact project_error τ α β

#print axioms projected_betti_error
end AbsoluteHodge.Bridge.Disk.Shore
