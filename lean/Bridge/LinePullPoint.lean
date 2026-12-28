module
public import Bridge.LinePull
public import Bridge.HodgeHolomorphicPoint

/-! Non-isolation on the base pulls back to a specified étale sheet.
This direction uses only local homeomorphisms and parallel transport. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open scoped BSD.Common.Analytic
open AlgebraicGeometry CategoryTheory

theorem nonisolated_pull_map {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    [OpenLC D] [OpenLC E] {V : D → Type} {W : E → Type}
    (T : PathSys V) (S : PathSys W) (P : ∀ x, V x → Prop) (Q : ∀ y, W y → Prop)
    {f : D → E} (hf : IsLocalHomeomorph f) (g : ∀ x, W (f x) → V x)
    (hg : (S.comap hf.continuous).Maps T g)
    (h : ∀ x v, Q (f x) v → P x (g x v))
    (x : D) (v : W (f x)) (hv : Nonisolated S Q (f x) v) : Nonisolated T P x (g x v) := by
  obtain ⟨U,hx,hU,hc⟩ := (OpenLC.basis x).ex_mem
  let z : U := ⟨x,hx⟩
  have := hU.locallyPathConnectedSpace
  have hi := hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hk := hf.comp hi
  obtain ⟨s,hs,es⟩ := (S.comap hk.continuous).trivial.exists_flat (x := z) v
  have hsf : ((S.comap hf.continuous).comap hi.continuous).Flat s := by
    rw [← PathSys.comap_comp]
    exact hs
  have hv' : Nonisolated S Q ((f ∘ Subtype.val) z) (s z) := es.symm ▸ hv
  have hP := (nonisolated_chart S Q _ hk z s hs).mp hv'
  have hG := (hg.comap hi.continuous).flat hsf
  have hr := (nonisolated_chart T P _ hi z _ hG).mpr (hP.mono fun w hw => h _ _ hw)
  exact (congrArg (fun u => Nonisolated T P x (g x u)) es).mp hr

variable {k A R : Type} [Field k] [CommRing A] [CommRing R] (b : A →+* R)
    (hb : b.IsEtCover) {X : QP R} (hX : X.Proj) (a : k →+* A) (s : k →+* ℂ)
    [OpenLC ((Sch.spec a).pt s)] [OpenLC ((Sch.spec (b.comp a)).pt s)]
local notation "σ" => Param.spec (b.comp a) s
local notation "τ" => Param.spec a s
local notation "Y" => X.restrict b hb.etale.smooth_ET
local notation "hY" => restrict_proj b hb hX

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem restrict_nonisolated (x : (Sch.spec (b.comp a)).pt s) (n p : ℤ)
    (v : (Y).B (((Sch.specMap (a := a) b rfl).app s x).val) ℂ)
    (hv : Nonisolated (((hY).woven.threaded τ).transport ℂ)
      (condition Y τ n p) ((Sch.specMap (a := a) b rfl).app s x) v) :
    Nonisolated ((hX.woven.threaded σ).transport ℂ)
      (condition X σ n p) x ((X.restrictIncl b hb.etale.smooth_ET).B x.val ℂ v) := by
  let T := hX.woven.threaded (σ)
  let S := (hY).woven.threaded (τ)
  have : Etale (Sch.specMap (a := a) b rfl).scheme.left := (Sch.etale_specMap_iff rfl).mpr hb.etale
  have hf := (Sch.specMap (a := a) b rfl).isLocalHomeomorph_app s
  let i := X.restrictIncl b hb.etale.smooth_ET
  refine nonisolated_pull_map (T.transport ℂ) (S.transport ℂ) (condition X (σ) n p)
    (condition (Y) (τ) n p) hf (fun w => i.B w.val ℂ) ?_ ?_ x v hv
  · intro w z q u
    have e := T.motionQ_natural (((hY).bc b).woven.threaded (σ)) ℂ i q u
    rw [PathSys.comap_along, S.transport_along,T.transport_along,S.motionQ_push]
    refine Eq.trans ?_ e.symm
    induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  · intro w u hu
    unfold condition at hu ⊢
    have e := (i.B w.val ℂ).part_apply₀ n u
    exact (congrArg (fun z => z ∈ (X.MH w.val).F p) e).mpr ((QP.MH_pull i w.val).f p hu)

theorem restrict_nonisolated_rational (x : (Sch.spec (b.comp a)).pt s) (p : ℕ)
    (v : ((Y).B (((Sch.specMap (a := a) b rfl).app s x).val) ℚ).slice (2*(p:ℤ)))
    (w : (X.B x.val ℚ).slice (2*(p:ℤ)))
    (e : (X.restrictIncl b hb.etale.smooth_ET).B x.val ℚ v.val = w.val)
    (hv : Nonisolated (((hY).woven.threaded τ).transport ℂ)
      (condition Y τ (2*(p:ℤ)) p) ((Sch.specMap (a := a) b rfl).app s x) (complexBetti v.val)) :
    Nonisolated ((hX.woven.threaded σ).transport ℂ)
      (condition X σ (2*(p:ℤ)) p) x (complexBetti w.val) := by
  have eq : (X.restrictIncl b hb.etale.smooth_ET).B x.val ℂ (complexBetti v.val) =
      complexBetti w.val := by
    rw [← e]
    exact bPull_bCoeff ((X.restrictIncl b hb.etale.smooth_ET).cont x.val)
      (algebraMap ℚ ℂ).toAddMonoidHom _
  exact (congrArg (Nonisolated ((hX.woven.threaded σ).transport ℂ)
    (condition X σ (2*(p:ℤ)) p) x) eq).mp
      (restrict_nonisolated b hb hX a s x (2*(p:ℤ)) p _ hv)

end AbsoluteHodge.Bridge.Disk
