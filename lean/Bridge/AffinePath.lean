module
public import Bridge.AffineSelected

/-! Isolation on paths of complex ring points. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Filter Topology
open scoped Common.Analytic TensorProduct
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Parameters n} {Z : QP (Localization.Away f)} (h : Z.Proj)
local notation "A" => Localization.Away f

def ringRigid (s : A →+* ℂ) (J : Finset (Fin n)) (p : ℕ)
    (v : (Z.B s ℚ).slice (2*(p:ℤ))) : Prop :=
  ∃ U ∈ 𝓝 s, ∀ (t : A →+* ℂ) (γ : Path s t), (∀ u, γ u ∈ U) →
    (∀ i ∈ J, pointCoords f t i = pointCoords f s i) →
    complexBetti (h.woven.motionQ ℚ (PathQ.mk γ) v.val) ∈ (Z.MH t).F p → t = s

def ringIsolation : Prop :=
  ∀ (s : A →+* ℂ) (J : Finset (Fin n)),
    (∀ i ∈ J, pointCoords f s i ∈ Set.range (algebraMap qbar ℂ)) →
    ∀ (p : ℕ) (v : (Z.B s ℚ).slice (2*(p:ℤ))),
    complexBetti v.val ∈ (Z.MH s).F p → ringRigid h s J p v →
    ∀ i, pointCoords f s i ∈ Set.range (algebraMap qbar ℂ)

theorem point_principal (x : domainQ f) :
    pointCoords f (principalMap f x) = x.val :=
  congrArg Subtype.val ((principalPoints f).symm_apply_apply x)

set_option backward.isDefEq.respectTransparency false in
theorem slice_of_ring (hi : ringIsolation h) : SliceIsolation h := by
  intro x p v hv J hJ U hu hiso
  rw [← point_principal x]
  apply hi (principalMap f x) J (by rw [point_principal];exact hJ) p v hv
  let e := principalPoints f
  have he : e.symm (principalMap f x) = x := e.symm_apply_apply x
  refine ⟨e.symm ⁻¹' U,e.symm.continuous.continuousAt (he.symm ▸ hu),?_⟩
  intro t γ hg hj hh
  obtain ⟨y,rfl⟩ := e.surjective t
  let δ : Path x y :=
    (γ.map e.symm.continuous).cast he.symm (e.symm_apply_apply y).symm
  have eq : δ.map (principalMap f).continuous = γ :=
    Path.ext (funext fun u => e.apply_symm_apply (γ u))
  change ∀ i ∈ J, pointCoords f (principalMap f y) i = pointCoords f (principalMap f x) i at hj
  rw [point_principal,point_principal] at hj
  apply congrArg e
  apply hiso y δ hg hj
  change complexBetti (h.woven.motionQ ℚ (PathQ.mk (δ.map (principalMap f).continuous)) v.val) ∈ _
  rwa [eq]

end AbsoluteHodge.Bridge.Disk

