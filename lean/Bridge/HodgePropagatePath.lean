module
public import OAI.NumberTheory.BirchSwinnertonDyer.Covers
public import Bridge.HodgePropagate
public import Mathlib.Topology.LocallyConstant.Basic

/-! Analytic continuation of the germ through the étalé space of a local system. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD.Plate Filter Topology

variable {X : Type} [TopologicalSpace X] [OpenLC X] {V : X → Type}
    (T : PathSys V) (P : ∀ x, V x → Prop)

def Germ (x : X) (v : V x) : Prop :=
  ∀ᶠ y : T.Total in 𝓝 (⟨x,v⟩ : T.Total), P y.base y.val

theorem germ_chart {U : Type} [TopologicalSpace U] [LocallyPathConnectedSpace U]
    (i : U → X) (hi : IsLocalHomeomorph i) (s : ∀ w, V (i w))
    (hs : (T.comap hi.continuous).Flat s) (z : U) :
    Germ T P (i z) (s z) ↔ ∀ᶠ w in 𝓝 z, P (i w) (s w) := by
  let j : U → T.Total := fun w => ⟨i w,s w⟩
  have hj : IsLocalHomeomorph j := IsLocalHomeomorph.of_comp (g := T.proj)
    hi T.isCoveringMap_proj.isLocalHomeomorph (T.continuous_section hs)
  unfold Germ
  rw [← hj.map_nhds_eq z]
  rfl

def Equations : Prop :=
  ∀ x, ∃ (U : Set ℂ) (_ : IsOpen U) (_ : SimplyConnectedSpace U)
    (i : U → X) (hi : IsLocalHomeomorph i) (z : U), i z = x ∧
    ∀ (s : ∀ w, V (i w)), (T.comap hi.continuous).Flat s →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (f : ℂ → E),
        AnalyticAt ℝ f (z:ℂ) ∧ ∀ᶠ w in 𝓝 z, (P (i w) (s w) ↔ f w = 0)

theorem local_constancy (he : Equations T P) :
    IsLocallyConstant (fun y : T.Total => Germ T P y.base y.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x,v⟩
  obtain ⟨U,hU,hc,i,hi,z,rfl,test⟩ := he x
  let := hU.locallyPathConnectedSpace
  obtain ⟨s,hs,rfl⟩ := (T.comap hi.continuous).trivial.exists_flat v
  obtain ⟨E,_,_,_,f,hf,h⟩ := test s hs
  let j : U → T.Total := fun w => ⟨i w,s w⟩
  have hj : IsLocalHomeomorph j := IsLocalHomeomorph.of_comp (g := T.proj)
    hi T.isCoveringMap_proj.isLocalHomeomorph (T.continuous_section hs)
  have a : ∀ᶠ w in 𝓝 (z:ℂ), ((∀ᶠ t in 𝓝 w, f t = 0) ↔ ∀ᶠ t in 𝓝 (z:ℂ), f t = 0) :=
    stable (E:=E) ⟨f,hf,Eventually.of_forall (fun _ => Iff.rfl)⟩
  have hv (w : U) (hw : ∀ᶠ t in 𝓝 w, (P (i t) (s t) ↔ f t = 0)) :
      Germ T P (i w) (s w) ↔ ∀ᶠ t in 𝓝 (w:ℂ), f t = 0 := by
    rw [germ_chart T P i hi s hs w, ← hU.isOpenEmbedding_subtypeVal.map_nhds_eq w, eventually_map]
    exact eventually_congr hw
  rw [← hj.map_nhds_eq z, eventually_map]
  filter_upwards [continuous_subtype_val.continuousAt.eventually a, eventually_eventually_nhds.mpr h]
    with w hw hw'
  exact propext ((hv w hw').trans (hw.trans (hv z h).symm))

theorem along (he : Equations T P) {x y : X} (v : V x)
    (h : Germ T P x v) (γ : PathQ x y) :
    P y (T.along γ v) := by
  have H := T.isCoveringMap_proj
  obtain ⟨q⟩ := (H.joined_iff (T.fiber x v) (T.fiber y (T.along γ v))).mpr
    ⟨γ, (T.maps_fiber γ v).symm⟩
  have eq := ((local_constancy T P he).comp_continuous q.continuous).apply_eq_of_preconnectedSpace 0 1
  rw [Function.comp_apply,Function.comp_apply,q.source,q.target] at eq
  have hg : Germ T P y (T.along γ v) := eq.mp h
  exact hg.self_of_nhds

end AbsoluteHodge.Bridge.Disk
