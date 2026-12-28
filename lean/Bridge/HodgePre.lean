module
public import Polar.Family
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The local fixed part of a realization is a direct summand if locally fixed
rational covectors pair perfectly with locally fixed rational vectors. The
splitting is functorial for locally equivariant morphisms. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.FixedRows
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology
open AbsoluteHodge.Polar

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W} {f : V →ₗ[ℚ] W}

def Fix (X : Rzn V) (v : V) : Prop :=
  ∀ᶠ g in 𝓝 1, X.ρ g (emb ℚ_[2] v) = emb ℚ_[2] v

def Row (X : Rzn V) (e : Dual ℚ V) : Prop :=
  ∀ᶠ g in 𝓝 1, ∀ x, BC.row e (X.ρ g x) = BC.row e x

def Inter (X : Rzn V) (Y : Rzn W) (f : V →ₗ[ℚ] W) : Prop :=
  ∀ᶠ g in 𝓝 1, ∀ x, f.baseChange ℚ_[2] (X.ρ g x) = Y.ρ g (f.baseChange ℚ_[2] x)

theorem Row.pull {e : Dual ℚ W} (h : Row Y e) (hf : Inter X Y f) : Row X (e ∘ₗ f) := by
  filter_upwards [h,hf] with g hg hgf x
  rw [BC.row_comp,BC.row_comp,hgf,hg]

theorem Fix.map {v : V} (h : Fix X v) (hf : Inter X Y f) : Fix Y (f v) := by
  filter_upwards [h,hf] with g hg hgf
  rw [← baseChange_emb, ← hgf,hg]

theorem fix_iff {R : Type} [CommRing R] (Z : QP R) (b : R →+* Qbar) (p : ℕ)
    (hp : Z.Proj) (v) : Fix (weightZero Z b p) v ↔ v ∈ hodgeSpace (weightZero Z b p) :=
  (hodge_span_dyadic Z b p hp _).symm.trans (emb_mem ℚ_[2])

theorem fixed_row_iff {B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ} [B.IsPerfPair]
    (hb : X.Pair Y Rzn.unit B (𝓝 1)) (v : V) : Fix X v ↔ Row Y (B v) := by
  have he (x : V) (y) : ext₂ ℚ_[2] B (emb ℚ_[2] x) y = (B x).baseChange ℚ_[2] y := by
    induction y using induction_emb <;> simp [*]
  have he' (x) (y : W) : ext₂ ℚ_[2] B x (emb ℚ_[2] y) = (B.flip y).baseChange ℚ_[2] x := by
    induction x using induction_emb <;> simp [*]
  constructor
  · intro h
    filter_upwards [h, hb.gal] with g hg hB y
    have k := hB (emb ℚ_[2] v) y
    rw [hg, unit_ρ, Module.End.one_apply, he, he] at k
    exact congrArg (BC.line ℚ ℚ_[2]) k
  · intro h
    obtain ⟨G,o,_,a⟩ := Y.exists_acts
    have op : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), g ∈ G := o.mem_nhds G.one_mem
    filter_upwards [h, hb.gal, op] with g hg hB hG
    have e (y) : ext₂ ℚ_[2] B (X.ρ g (emb ℚ_[2] v)) y = ext₂ ℚ_[2] B (emb ℚ_[2] v) y := by
      let u := Y.ρ g⁻¹ y
      have hu : Y.ρ g u = y := by
        rw [show u = _ from rfl, ← Module.End.mul_apply, ← a hG (G.inv_mem hG),
          mul_inv_cancel, Y.one, Module.End.one_apply]
      have k := hB (emb ℚ_[2] v) u
      rw [hu,unit_ρ,Module.End.one_apply, he] at k
      rw [k,he]
      apply (BC.line ℚ ℚ_[2]).injective
      exact (hg u).symm.trans (by rw [hu];rfl)
    have h0 : (⨅ y : W, LinearMap.ker (B.flip y)) = ⊥ := by
      apply bot_unique
      intro x hx
      rw [Submodule.mem_iInf] at hx
      rw [Submodule.mem_bot]
      apply (LinearMap.IsPerfPair.bijective_left B).injective
      rw [map_zero]
      exact LinearMap.ext fun y => LinearMap.mem_ker.mp (hx y)
    rw [← sub_eq_zero, ← Submodule.mem_bot ℚ_[2], ← Submodule.baseChange_bot, ← h0,
        BC.bc_iInf, Submodule.mem_iInf]
    intro y
    rw [BC.bc_ker, LinearMap.mem_ker, map_sub, sub_eq_zero, ← he', ← he', e]

end AbsoluteHodge.Bridge.FixedRows
