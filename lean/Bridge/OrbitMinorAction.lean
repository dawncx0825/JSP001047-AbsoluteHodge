module
public import Bridge.OrbitMinor

/-! Continuous integral quotient representation in a basis of actual orbit rows.
The ambient group is arbitrary. Only the given representation needs continuity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitMinor
open Matrix Module Topology
local notation "Z" => ℤ_[2]
local notation "F" => ℚ_[2]

variable {n : Type} {G : Type*} [Fintype n] [DecidableEq n] [Group G] {q : ℕ}

/-- The row action, before any dualization. -/
def orbit (ρ : G →* GL n Z) (e : n → ℤ) (g : G) : n → Z :=
  (fun j => (e j : Z)) ᵥ* (ρ g).val

namespace Pivot

variable {ρ : G →* GL n Z} {e : n → ℤ} (p : Pivot (orbit ρ e) q)

def act (g : G) : Matrix (Fin q) (Fin q) Z :=
  of fun i => p.coeff (p.pick i * g)

theorem equiv (g : G) : p.act g * p.T = p.T * (ρ g).val := by
  ext i j
  have h := p.expand (p.pick i * g)
  rw [orbit,map_mul,Units.val_mul,← Matrix.vecMul_vecMul] at h
  exact congrFun h j

theorem cancel {m : Type} {M N : Matrix m (Fin q) Z} (h : M * p.T = N * p.T) :
    M = N := by
  ext i j
  exact congrFun (p.injective (a₁ := M i) (a₂ := N i) (funext fun k => congrFun (congrFun h i) k)) j

def matrixRep : G →* Matrix (Fin q) (Fin q) Z where
  toFun := p.act
  map_one' := p.cancel (by rw [p.equiv,map_one,Units.val_one,Matrix.mul_one,Matrix.one_mul])
  map_mul' g h := p.cancel (by rw [p.equiv,map_mul,Units.val_mul,Matrix.mul_assoc,
    p.equiv,← Matrix.mul_assoc (p.act g),p.equiv,Matrix.mul_assoc])

def induced : G →* GL (Fin q) Z := p.matrixRep.toHomUnits

theorem intertwine (g : G) : (p.induced g).val * p.T = p.T * (ρ g).val := p.equiv g

theorem mark : p.coeff 1 ᵥ* p.T = fun j => (e j : Z) := by
  rw [p.expand,orbit,map_one,Units.val_one,vecMul_one]

theorem coordinate (g : G) : p.coeff 1 ᵥ* (p.induced g).val = p.coeff g := by
  apply p.injective
  dsimp only
  rw [vecMul_vecMul,p.intertwine,← vecMul_vecMul,p.mark,p.expand]
  rfl

theorem hit (i : Fin q) : p.coeff 1 ᵥ* (p.induced (p.pick i)).val = Pi.single i 1 := by
  rw [p.coordinate]
  apply p.injective
  dsimp only
  rw [p.expand,Matrix.single_one_vecMul]
  rfl

private theorem embedding : IsEmbedding (fun u => u ᵥ* p.T) := by
  have hc : Continuous (fun u => u ᵥ* p.T) := by
    apply continuous_pi
    intro j
    change Continuous (fun u : Fin q → Z => ∑ i, u i * p.T i j)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  exact (hc.isClosedEmbedding p.injective).isEmbedding

theorem continuous_induced [TopologicalSpace G] (hc : Continuous ρ) :
    Continuous p.induced := by
  have lift (f : G → G) (hf : Continuous (fun g => ρ (f g))) :
      Continuous (fun g => (p.induced (f g)).val) := by
    have hm : Continuous (fun g => p.T * (ρ (f g)).val) :=
      continuous_const.matrix_mul (Units.continuous_val.comp hf)
    apply continuous_matrix
    intro i j
    suffices Continuous (fun g => (p.induced (f g)).val i) from
      (continuous_apply j).comp this
    apply p.embedding.continuous_iff.mpr
    apply continuous_pi
    intro k
    change Continuous (fun g => ((p.induced (f g)).val * p.T) i k)
    simp_rw [p.intertwine]
    exact hm.matrix_elem i k
  refine Units.continuous_iff.mpr ⟨lift id hc,?_⟩
  simp_rw [← map_inv]
  exact lift (fun g => g⁻¹) (by simp_rw [map_inv];exact hc.inv)

end Pivot

/-- Extract actual translates with a continuous action on their coordinates. -/
theorem select [TopologicalSpace G] (ρ : G →* GL n Z) (hc : Continuous ρ)
    (e : n → ℤ) (hr : finrank F (fieldSpan (orbit ρ e)) = q) :
    ∃ p : Pivot (orbit ρ e) q, Continuous p.induced ∧
      (∀ g, (p.induced g).val * p.T = p.T * (ρ g).val) ∧
      (∀ i, p.coeff 1 ᵥ* (p.induced (p.pick i)).val = Pi.single i 1) ∧
      Submodule.span Z (Set.range p.T.row) = Submodule.span Z (Set.range (orbit ρ e)) := by
  obtain ⟨p⟩ := pick hr
  exact ⟨p,p.continuous_induced hc,p.intertwine,p.hit,p.spans⟩

end AbsoluteHodge.Bridge.OrbitMinor
