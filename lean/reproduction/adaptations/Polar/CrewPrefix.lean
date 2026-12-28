module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Nonsplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bouquet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pipe.Contract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Workshop

/-!
# Hodge tensors and dyadic fixed spaces
-/

@[expose] public section
noncomputable section

/-! ## Orbit-span consequence for a self-paired realization -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Box
open BSD Plate ExtQ Rzn TensorProduct Module Filter P6.Higher
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}

def tug (e : Dual ℚ V) : V ⊗[ℚ] V →ₗ[ℚ] V :=
  (TensorProduct.rid ..).toLinearMap ∘ₗ TensorProduct.map .id e

lemma tug_tmul (e : Dual ℚ V) (v w) : tug e (v ⊗ₜ w) = e w • v := rfl

/-- Orbit span with its packet properties (orbit differences suffice). -/
structure Flutter (X : Rzn V) (x : V) (P : Submodule ℚ V) : Prop where
  hull (S : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    P.baseChange ℂ ≤ S ↔ ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ x) - emb ℂ x ∈ S
  le : P.baseChange ℂ ≤ X.F 0
  find : Disjoint (P.baseChange ℂ) (X.F 1) → P ≠ ⊥ →
    ∃ y ∈ P.baseChange ℂ, y ≠ 0 ∧ ∀ᶠ g in 𝓝 1, X.rhoC g y = y

def FloatRule : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}, X.Eligible →
  ∀ a : V ⊗[ℚ] V, (∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a) →
  ∀ e : Dual ℚ V, X.F 1 ≤ (BC.row e).ker → ∃ P, Flutter X (tug e a) P

end BSD.P7.Box

/-! ## Capturing contractions by a program -/

namespace BSD.P7.Box
open BSD Plate ExtQ Rzn TensorProduct Module Filter P6.Higher
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}

open P6.PoGeo

lemma tug_pair (e : Dual ℚ V) (x y : ℂ ⊗[ℚ] V) :
    (tug e).baseChange ℂ (pair ℂ x y) = BC.row e y • x := by
  rw [tug, LinearMap.baseChange_comp, LinearMap.comp_apply, map_pair]
  simp only [LinearMap.baseChange_id, LinearMap.id_apply]
  exact Pipe.Endcap.cap_pair x (e.baseChange ℂ y)

/-- Invariant paired tensor: all contractions against rows holomorphic
in the sense of annihilating `F 1` lie in step zero of a single
program. -/
lemma balloon (w : Workshop) (hx : X.Eligible) (a : V ⊗[ℚ] V) (hne : a ≠ 0)
    (ha : ∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a) :
    ∃ L t p, ∃ r : Program L t p X.leaf,
      r.far ≤ X.F ∧ ∀ e : Dual ℚ V, X.F 1 ≤ (BC.row e).ker →
        emb ℂ (tug e a) ∈ r.far 0 := by
  obtain ⟨b, hb⟩ := w.bloom hx
  obtain ⟨n, F, G, h, hF, hG⟩ := hb.bubble
  let Y := (X.twist b).leaf
  have tag : ∀ᶠ g in 𝓝 1,
      (Y.tensor Y).gal g (emb ℚ_[2] a) = cycl₂ g ^ (b+b) • emb ℚ_[2] a := by
    filter_upwards [ha] with g hg
    have e : (X.tensor X).ρ g (emb ℚ_[2] a) = emb ℚ_[2] a := by
      rwa [← (changeV_injective dy).eq_iff, ← rhoC_changeV, changeV_emb]
    suffices ∀ z, (Y.tensor Y).gal g z = cycl₂ g ^ (b+b) • (X.tensor X).ρ g z by rw [this, e]
    intro z
    induction z using induction_pair with
    | pair =>
      rw [Leaf.tensor_gal, tensor_ρ, zpow_add₀ (cycl₂_ne_zero g)]
      simp [Y, Rzn.leaf, twist_ρ, smul_smul]
    | add => simp [*, smul_add]
  obtain ⟨i, hi, hai, he⟩ := h.spell.line w.rule (by simp [Leaf.tensor, Rzn.leaf]) a
    (tag.mono fun g hg => by rw [hg]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have e : -i = b+b := by
    apply cycl₂_zpow_inj
    have h0 := (map_ne_zero_iff _ (emb_injective ℚ_[2])).mpr hne
    filter_upwards [tag, he] with g hg hh
    exact smul_left_injective _ h0 (hh.symm.trans hg)
  rw [abs_le] at hi
  have r := h.left.call (-b) (by rw [abs_le]; omega)
  rw [twist_leaf, Leaf.twist_twist, add_neg_cancel, Leaf.twist_zero] at r
  obtain ⟨L, t, p, r, hr⟩ := r
  refine ⟨_, _, _, r, ?_, ?_⟩
  · intro j
    rw [hr]
    simpa [twist_F] using hF (j + -b)
  · intro ℓ hℓ
    rw [hr, zero_add, ← baseChange_emb, ← Submodule.mem_comap]
    refine overlay_le ?_ hai
    intro j k hjk x hx y hy
    rw [Submodule.mem_comap, tug_pair]
    by_cases l : -b ≤ j
    · exact Submodule.smul_mem _ _ (h.left.anti l hx)
    have : BC.row ℓ y = 0 := hℓ (X.good.f_anti (show 1 ≤ k+b by omega) (hG k hy))
    simp [this]

local notation "VC" => ℂ ⊗[ℚ] V

/-- Testing by a complex row gives the contraction on the other side. -/
private lemma spring (e : Dual ℚ V) (a : V ⊗[ℚ] V)
    (ha : ∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a)
    (ℓ : Dual ℂ (ℂ ⊗[ℚ] V)) :
    ∃ y : VC, (∀ f : Dual ℚ V, BC.row f y = ℓ (emb ℂ (tug f a))) ∧
      ∀ᶠ g in 𝓝 1, BC.row e (X.rhoC g y) =
        ℓ (X.rhoC g⁻¹ (emb ℂ (tug e a))) := by
  let t := TensorProduct.lift (ℓ.smulRight LinearMap.id) ∘ₗ (cross ℂ V V).symm.toLinearMap
  have hh (x y) : t (pair ℂ x y) = ℓ x • y := by simp [t]
  refine ⟨t (emb ℂ a), ?_, ?_⟩
  · intro f
    rw [← baseChange_emb]
    induction (emb ℂ a) using induction_pair <;>
      simp [*, tug_pair, smul_eq_mul, mul_comm]
  · obtain ⟨G, hG, -, h⟩ := X.exists_acts
    filter_upwards [ha, hG.mem_nhds G.one_mem] with g hg hm
    rw [← baseChange_emb]
    conv_rhs => rw [← hg]
    induction (emb ℂ a) using induction_pair with
    | pair =>
      rw [hh, rhoC_pair, tug_pair, map_smul, map_smul, map_smul, ← End.mul_apply,
        ← h.rhoC_mul (G.inv_mem hm) hm]
      simp [mul_comm]
    | add => simp [*]

private lemma mem_shift (p : Submodule ℚ V) (y : VC) :
    y ∈ p.baseChange ℂ ↔ ∀ f ∈ p.dualAnnihilator, BC.row f y = 0 := by
  have e : p = ⨅ f ∈ p.dualAnnihilator, f.ker := by
    nth_rw 1 [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := p)]
    ext; rw [Submodule.mem_dualCoannihilator]; simp
  nth_rw 1 [e]
  simp [BC.bc_iInf, BC.row_eq_zero]

private lemma test_lift {A : Type} {F : Filter A} {M : Type}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {W : Submodule ℂ M} {x : A → M}
    (h : ∀ ℓ : Dual ℂ M, W ≤ ℓ.ker ↔ ∀ᶠ g in F, ℓ (x g) = 0)
    (S : Submodule ℂ M) : W ≤ S ↔ ∀ᶠ g in F, x g ∈ S := by
  constructor
  · intro he
    let b := finBasis ℂ (M ⧸ S)
    have : ∀ᶠ g in F, ∀ i, b.repr (S.mkQ (x g)) i = 0 :=
      eventually_all.mpr fun i => (h (b.coord i ∘ₗ S.mkQ)).mp (he.trans (fun y hy => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, show S.mkQ y = 0 by simpa, map_zero]))
    filter_upwards [this] with g hg
    have : S.mkQ (x g) = 0 := b.ext_elem (by simpa)
    simpa
  · intro e y hy
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),
      Submodule.mem_dualCoannihilator]
    exact fun ℓ hℓ => (h ℓ).mpr (e.mono fun _ => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _) hy

/-- The orbit-difference hull of the contraction is rational
and generated by contractions against rational rows still
annihilating `F 1`. Use the period orbit theorem to obtain a
rational annihilator `p` containing `F 1`; use the invariant
to dualize using contraction. -/
lemma wake (hx : X.Eligible) (a : V ⊗[ℚ] V)
    (ha : ∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a)
    (e : Dual ℚ V) (he : X.F 1 ≤ (BC.row e).ker)
    {B : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hB : ∀ f : Dual ℚ V, X.F 1 ≤ (BC.row f).ker → emb ℂ (tug f a) ∈ B) :
    ∃ P : Submodule ℚ V, P.baseChange ℂ ≤ B ∧
      ∀ S, P.baseChange ℂ ≤ S ↔
        ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ (tug e a)) - emb ℂ (tug e a) ∈ S := by
  obtain ⟨p, hp⟩ := orbitC_fixed hx e
  have hf : X.F 1 ≤ p.baseChange ℂ := by
    rw [← hx.rationalF 1, Submodule.span_le]
    obtain ⟨_, hg, h⟩ := orbitC hx e
    rintro x ⟨hd, hx⟩
    have hz : BC.row e x = 0 := he hx
    exact (hp x).mpr (by rw [hz]; exact (hg x).mp (h x hd hz))
  let P := Submodule.span ℚ {v | ∃ f ∈ p.dualAnnihilator, tug f a = v}
  have le (S) : P.baseChange ℂ ≤ S ↔ ∀ f ∈ p.dualAnnihilator, emb ℂ (tug f a) ∈ S := by
    rw [BC.bc_le]
    change P ≤ (S.restrictScalars ℚ).comap (emb ℂ) ↔ _
    simp [P, Submodule.span_le, Set.subset_def]
  refine ⟨P, (le B).mpr fun f h => hB f (fun x hx => (mem_shift p x).mp (hf hx) f h), ?_⟩
  have := X.finite
  apply test_lift
  intro ℓ
  obtain ⟨y, hy, hy'⟩ := spring e a ha ℓ
  simp only [le, LinearMap.mem_ker, ← hy, ← mem_shift, hp]
  nth_rw 2 [show (𝓝 (1 : GalAbs ℚ)) = Filter.map Inv.inv (𝓝 1) by simpa using nhds_inv (GalAbs ℚ) 1]
  rw [eventually_map]
  apply eventually_congr
  filter_upwards [hy'] with g hg
  rw [hg, map_sub, sub_eq_zero, hy]

private lemma reef (P : Submodule ℚ V) (x : VC)
    (h : ∀ S, P.baseChange ℂ ≤ S ↔ ∀ᶠ g in 𝓝 1, X.rhoC g x - x ∈ S) :
    ∃ Y : Leaf P, Y.mono = 1 ∧ Y.Hom X.leaf P.subtype := by
  have stab : ∀ᶠ g in 𝓝 1, P.baseChange ℂ ≤ (P.baseChange ℂ).comap (X.rhoC g) := by
    obtain ⟨K, hK, -, hk⟩ := exists_small ((h _).mp le_rfl)
    obtain ⟨G, hG, -, hg⟩ := X.exists_acts
    filter_upwards [hK.mem_nhds K.one_mem, hG.mem_nhds G.one_mem] with g a b
    rw [h]
    filter_upwards [hK.mem_nhds K.one_mem, hG.mem_nhds G.one_mem] with f c d
    rw [Submodule.mem_comap, map_sub, ← End.mul_apply, ← hg.rhoC_mul b d]
    simpa using Submodule.sub_mem _ (hk _ (K.mul_mem a c)) (hk _ a)
  let f := P.subtype.baseChange ℚ_[2]
  refine ⟨⟨1, fun g => f.leftInverse ∘ₗ X.ρ g ∘ₗ f⟩, rfl, fun _ => rfl, ?_⟩
  filter_upwards [stab] with g hg y
  rw [← changeS_baseChange dy] at hg
  have e : X.ρ g (f y) ∈ P.baseChange ℚ_[2] := by
    rw [← changeV_mem dy, ← rhoC_changeV]
    exact hg ((changeV_mem ..).mpr ⟨_, rfl⟩)
  change f (f.leftInverse (X.ρ g (f y))) = X.ρ g (f y)
  obtain ⟨z, hz⟩ := e
  rw [← hz, LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr ((BC.injective_bc _).mpr P.subtype_injective))]

lemma carry (w : Workshop) : FloatRule := by
  intro V _ _ X hx a ha e he
  by_cases h0 : a = 0
  · subst a
    exact ⟨⊥, by constructor <;> simp⟩
  obtain ⟨_, _, _, r, hr, h⟩ := balloon w hx a h0 ha
  obtain ⟨P, hP, hull⟩ := wake hx a ha e he h
  refine ⟨P, hull, hP.trans (hr 0), fun hd hn => ?_⟩
  have := X.finite
  have := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨Y, hy, hf⟩ := reef _ _ hull
  obtain ⟨y, hyne, hgal⟩ := w.rule.beacon Y hy
    (r.thenPipe (hf.reverse P.subtype_injective))
    (by
      rw [Program.far_thenPipe, Leaf.Hom.hits_reverse]
      exact top_unique (fun y _ => hP ⟨y, rfl⟩))
    (by
      rw [Program.far_thenPipe, Leaf.Hom.hits_reverse]
      exact bot_unique (fun y hy =>
        (map_eq_zero_iff _ ((BC.injective_bc _).mpr P.subtype_injective)).mp
          ((Submodule.disjoint_def.mp hd) _ ⟨y, rfl⟩ (hr 1 hy))))
  refine ⟨changeV dy (P.subtype.baseChange ℚ_[2] y), ?_, ?_, ?_⟩
  · rw [← changeS_baseChange dy, changeV_mem]
    exact ⟨_, rfl⟩
  · simp [map_eq_zero_iff _ (changeV_injective dy),
      map_eq_zero_iff _ ((BC.injective_bc _).mpr P.subtype_injective), hyne]
  · filter_upwards [hf.gal, hgal] with g hg hgy
    simpa [Rzn.leaf, hgy] using congrArg (changeV dy) (hg y).symm

end BSD.P7.Box
end OAI.NumberTheory.BirchSwinnertonDyer
