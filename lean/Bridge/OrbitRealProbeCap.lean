module
public import Bridge.OrbitRealCompactLow
public import Bridge.OrbitRealPuncturedRead

/-! Triviality on convex caps does not require compact parameter
sets. Apply the proper specialization theorem after pulling the
actual packet back along the cap. -/
@[expose] public noncomputable section
set_option maxHeartbeats 540000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Betti.Support Set Topology

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (F : VanPacket X P) {U : Set ℂ}

theorem cap_pull (h : Convex ℝ U) (g : C(U,F.good)) (t : U) (i : ℤ) :
    Function.Bijective (pullH ℚ (F.atFiber g t rfl) i) := by
  have := F.sep
  have cg := continuous_subtype_val.comp g.continuous
  have pr := (TopCart.pullback F.f.continuous cg).flip.isProperMap_f F.proper
  let p : C(F.probe g,U) := ⟨fun v => v.val.2,continuous_subtype_val.snd⟩
  refine CanMove.bijective_pull_fiber ℚ p pr (ExhaustiblyCollapses.convex h t)
    ?_ _ ?_ ?_ i
  · intro v
    have e : F.f v.1.1 ∈ F.good :=
      (show F.f v.1.1 = _ from v.2).symm ▸ (g v.1.2).2
    exact ((F.move _ e).pullback_subtype cg).empty
  · exact IsEmbedding.of_comp (F.atFiber g t rfl).continuous
      (show Continuous (fun v : F.probe g => v.val.1) from continuous_subtype_val.fst)
      (show IsEmbedding (fun x : F.Y (g t) => x.val) from .subtypeVal)
  · ext v
    constructor
    · rintro ⟨x,rfl⟩;rfl
    · intro (e : v.val.2 = t)
      exact ⟨⟨v.1.1,(show F.f v.1.1 = _ from v.2).trans
        (congrArg (fun s => (g s).val) e)⟩,Subtype.ext (Prod.ext rfl e.symm)⟩

end AbsoluteHodge.Bridge.Disk.Nearby
