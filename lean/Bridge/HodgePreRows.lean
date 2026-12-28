module
public import Bridge.HodgePre

/-! A criterion for lifting through a rational Galois-equivariant map.
No semisimplicity of the representations is assumed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.FixedRows
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology
open AbsoluteHodge.Polar

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W} {f : V →ₗ[ℚ] W}

def fixed (X : Rzn V) : Submodule ℚ V where
  carrier := {v | Fix X v}
  zero_mem' := Eventually.of_forall fun _ => by simp
  add_mem' h k := by
    filter_upwards [h,k] with g hg kg
    simp only [map_add,hg,kg]
  smul_mem' c _ h := by
    filter_upwards [h] with g hg
    rw [map_smul, map_rat_smul, hg]

structure Tests (X : Rzn V) : Prop where
  vec : ∀ v, Fix X v → (∀ e, Row X e → e v = 0) → v = 0
  cov : ∀ e, Row X e → (∀ v, Fix X v → e v = 0) → e = 0

theorem Tests.extend (h : Tests X) (a : Dual ℚ V) :
    ∃ e : Dual ℚ V, Row X e ∧ ∀ v, Fix X v → e v = a v := by
  have := X.finite
  let G := Submodule.span ℚ (Set.range
    (fun e : {e : Dual ℚ V // Row X e} => e.val ∘ₗ (fixed X).subtype))
  have hz : G.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun t ht => Subtype.ext (h.vec t t.property fun e he => ?_)
    exact (Submodule.mem_dualCoannihilator _).mp ht _ (Submodule.subset_span ⟨⟨e,he⟩,rfl⟩)
  have eq : G = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := G), hz,
      Submodule.dualAnnihilator_bot]
  have lift : ∀ b ∈ G, ∃ e : Dual ℚ V, Row X e ∧ e ∘ₗ (fixed X).subtype = b := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨e,rfl⟩ := h
      exact ⟨e,e.property,rfl⟩
    | zero =>
      refine ⟨0,Eventually.of_forall fun _ _ => ?_,rfl⟩
      simp [BC.row]
    | add b c _ _ hb hc =>
      obtain ⟨e,he,rfl⟩ := hb
      obtain ⟨f,hf,rfl⟩ := hc
      refine ⟨e+f,?_,rfl⟩
      filter_upwards [he,hf] with g hg kg x
      simp only [BC.row, LinearMap.baseChange_add, LinearMap.comp_apply, LinearMap.add_apply, map_add] at *
      rw [hg,kg]
    | smul c b _ hb =>
      obtain ⟨e,he,rfl⟩ := hb
      refine ⟨c • e,?_,rfl⟩
      filter_upwards [he] with g hg x
      simp only [BC.row, LinearMap.baseChange_smul, LinearMap.comp_apply, LinearMap.smul_apply,
        map_rat_smul] at *
      rw [hg]
  obtain ⟨e,he,ha⟩ := lift (a ∘ₗ (fixed X).subtype) (by rw [eq];exact Submodule.mem_top)
  exact ⟨e,he,fun v hv => DFunLike.congr_fun ha (⟨v,hv⟩ : fixed X)⟩

theorem lift (hx : Tests X) (hy : Tests Y) (hf : Inter X Y f)
    (v : W) (hv : Fix Y v) (h : v ∈ f.range) :
    ∃ u, Fix X u ∧ f u = v := by
  change v ∈ (fixed X).map f
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := (fixed X).map f),
    Submodule.mem_dualCoannihilator]
  intro a ha
  obtain ⟨e,he,eq⟩ := hy.extend a
  have hz : e ∘ₗ f = 0 := hx.cov _ (he.pull hf) fun u hu =>
    (eq _ (hu.map hf)).trans ((Submodule.mem_dualAnnihilator _).mp ha _ ⟨u,hu,rfl⟩)
  rw [← eq v hv]
  obtain ⟨u,rfl⟩ := h
  exact DFunLike.congr_fun hz u

end AbsoluteHodge.Bridge.FixedRows
