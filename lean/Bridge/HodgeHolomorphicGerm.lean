module
public import Bridge.HodgeHolomorphicFrame
public import Bridge.HodgePropagateEquations

/-! On an analytic curve a non-isolated marked Hodge point gives the
open germ on that same sheet, hence the Hodge condition along every path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {D : Type} [TopologicalSpace D] {V : D → Type}
    (t : PathSys V) (P : ∀ d, V d → Prop)

/-- Accumulation on the marked sheet. Other vectors over nearby points
do not contribute. -/
def Nonisolated (x : D) (v : V x) : Prop :=
  ∃ᶠ y : t.Total in 𝓝[≠] (⟨x,v⟩ : t.Total), P y.base y.val

theorem germ_of_zero_set [OpenLC D] {U : Set ℂ} (hU : IsOpen U) (i : U → D)
    (hi : IsLocalHomeomorph i) (z : U) (s : ∀ w, V (i w))
    (hs : (t.comap hi.continuous).Flat s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    (hf : AnalyticAt ℂ f (z:ℂ)) (he : ∀ᶠ w : U in 𝓝 z, P (i w) (s w) ↔ f w = 0)
    (hn : Nonisolated t P (i z) (s z)) : Germ t P (i z) (s z) := by
  let := hU.locallyPathConnectedSpace
  let j : U → t.Total := fun w => ⟨i w,s w⟩
  have hj : IsLocalHomeomorph j := IsLocalHomeomorph.of_comp (g := t.proj)
    hi t.isCoveringMap_proj.isLocalHomeomorph (t.continuous_section hs)
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h | h
  · rw [germ_chart t P i hi s hs z]
    filter_upwards [he,(continuous_subtype_val.tendsto z).eventually h] with w hw hz
    exact hw.mpr hz
  · exfalso
    apply hn
    rw [eventually_nhdsWithin_iff]
    change ∀ᶠ y : t.Total in 𝓝 (j z), y ∈ ({j z} : Set t.Total)ᶜ → ¬ P y.base y.val
    rw [← hj.map_nhds_eq z,eventually_map]
    filter_upwards [he,(continuous_subtype_val.tendsto z).eventually
      (eventually_nhdsWithin_iff.mp h)] with w hw hz hne hP
    exact hz (fun eq => hne (congrArg j (Subtype.ext eq))) (hw.mp hP)

variable [OpenLC D] {R : Type} [CommRing R] {X : QP R} (hX : X.Proj)
    (σ : Param R D) (n p : ℤ)
local notation "T" => hX.woven.threaded σ

theorem germ_of_nonisolated (he : HasCharts X σ) {x : D} (v : X.B (σ x) ℂ)
    (hn : Nonisolated ((T).transport ℂ) (condition X σ n p) x v) :
    Germ ((T).transport ℂ) (condition X σ n p) x v := by
  obtain ⟨U,hU,hc,i,hi,z,rfl,hv⟩ := he x
  obtain ⟨s,hs,rfl⟩ := (((T).transport ℂ).comap hi.continuous).trivial.exists_flat v
  have hs' : (((T).pull i hi.continuous).transport ℂ).Flat s := by
    rw [← (T).transport_comap]
    exact hs
  obtain ⟨E,_,_,f,hf,h⟩ := holomorphic_flat hX (σ.pull i hi.continuous) n p z hU hv s hs'
  exact germ_of_zero_set ((T).transport ℂ) (condition X σ n p) hU i hi z s hs hf h hn

theorem propagate_nonisolated (he : HasCharts X σ) {x y : D} (v : X.B (σ x) ℂ)
    (hd : (X.B (σ x) ℂ).Deg n v)
    (hn : Nonisolated ((T).transport ℂ) (condition X σ n p) x v) (γ : PathQ x y) :
    (T).motionQ ℂ γ v ∈ (X.MH (σ y)).F p :=
  propagate hX σ n p he v hd (germ_of_nonisolated hX σ n p he v hn) γ

end AbsoluteHodge.Bridge.Disk
