module
public import Bridge.SeedTrails
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents

/-! Return estimates on the original marked component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {W Z : Hall} {σ : Type} [Fintype σ]

def identitySpread (W : Hall) : Widen W W where
  toPass := Pass.id W
  pointed := rfl
  etale := RingHom.Etale.of_bijective Function.bijective_id

theorem identity_corner (f : Hom Z W) : Corner (Hom.id W) f f (Hom.id Z) := by
  refine ⟨rfl,Z.A,inferInstance,inferInstance,f.ψ,RingHom.id _,AlgHom.id Z.E Z.A,?_,
    rfl,rfl,Clopen.of_bijective Function.bijective_id⟩
  refine ⟨⟨f.comm,fun _ => rfl,rfl⟩,?_⟩
  intro T _ _ u v h
  let g : Z.A →ₐ[Z.E] T := ⟨v,h.right⟩
  refine ⟨g,⟨h.comm.symm,rfl⟩,fun b hb => ?_⟩
  exact AlgHom.ext fun a => DFunLike.congr_fun hb.2 a

theorem identity_lift (p : Pair W σ) : p.LiftOf (identitySpread W) p :=
  ⟨Pass.id p.Z,identity_corner p.pass.toHom,rfl,⟨rfl,rfl,fun _ _ => rfl⟩,
    ⟨rfl,rfl,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem original_returns {ι : Type} [Fintype ι] {g : ι → W.A} {idx : σ → ι}
    {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ} (h : Trail c k γ α) :
    ∃ r : ℕ → ℝ, k.Little r ∧ ∀ᶠ n in atTop,
      (c n).link.fine.Offers (c n).pass g (FineCost (k.k n) α) ∧
      (c n).link.coarse.Offers (c n).pass g (CoarseCost (r n)) := by
  obtain ⟨q,hq,hc⟩ := h.cheap
  obtain ⟨r,hr,h'⟩ := h.offers (identitySpread W) g q hq
  exact ⟨r,hr,h'.mono fun n hn => hn _ (identity_lift _) (hc n).1.field⟩

end AbsoluteHodge.Bridge

