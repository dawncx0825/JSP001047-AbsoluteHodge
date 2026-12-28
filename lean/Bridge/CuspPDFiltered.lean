module

public import OAI.NumberTheory.Transcendence.Geo.PD.Perfect
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
public import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

/-! Inverse Poincaré duality with the actual relative-cell filtration.
The map is the Künneth contraction of the diagonal. The evaluation lemma
identifies it with the inverse of the pairing, including the cochain sign. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix
open OAI.NumberTheory.Transcendence Cell Betti MumfordTate Groups
open scoped TensorProduct
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {s : K →+* ℂ} {D X U : SchFT K}
    {b : D ⟶ X} {j : U ⟶ X} {d : ℕ} {i k : ℤ}
    [AnRegular] [Poincare] [KunB] [HBFinite] [ArchTateTheory]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (u : (single U).Frames s i I) (v : (pair b).Frames s k J)
local notation "s₀" => Sp.pt s

def contraction (s : K →+* ℂ) (b : D ⟶ X) (j : U ⟶ X)
    (d : ℕ) (h : i + k = 2 * (d : ℤ)) :
    Module.Dual ℚ ((single U).HB (Sp.pt s) ℚ i) →ₗ[ℚ] (pair b).HB (Sp.pt s) ℚ k :=
  TensorProduct.sliceL (kunPull (diagonalB (Sp.pt s) ℚ b j d) (𝟙 _) h)

theorem contraction_evaluation (p : SFT.PDPair b j d) (h : i+k = 2*(d:ℤ)) (hi : Even i)
    (f : Module.Dual ℚ ((single U).HB s₀ ℚ i)) (x : (single U).HB s₀ ℚ i) :
    dualPairB s₀ ℚ b j d h x (contraction s b j d h f) = f x := by
  have e : Cx.sign i = 1 :=
    (Cx.sign_eq_of_even (j := 0) (by simpa using hi)).trans Cx.sign_zero
  have a := isInverse_dualPairB s₀ ℚ p h
  rw [e,one_smul] at a
  rw [contraction,kunPull,pullB,pullS_id]
  exact LinearMap.congr_fun (a.apply_sliceFirst f) x

def pdMatrix (j : U ⟶ X) (d : ℕ) (h : i+k = 2*(d:ℤ)) : Matrix J I ℂ :=
  LinearMap.toMatrixOver (algebraMap ℚ ℂ) u.b.dualBasis v.b (contraction s b j d h)

theorem pdMap (p : SFT.PDPair b j d) (h : i+k = 2*(d:ℤ)) :
    ((single U).gsys s i u.b).dual.IsHom
      (((pair b).gsys s k v.b).tateTwist (GSys.tate s) d) (pdMatrix u v j d h) :=
  isHom_kunPull (fun g => g.act_diagonalB p) (𝟙 _) h u.b v.b

theorem pdFiltered (p : SFT.PDPair b j d) (h : i+k = 2*(d:ℤ))
    {r : ℤ} {x : I → ℂ} (hx : x ∈ u.mhs.dual.F r) :
    v.B (pdMatrix u v j d h *ᵥ x) ∈ (pair b).F s k (r + d) := by
  have a := (pdMap u v p h).map_F_le (hodgeGauge s) r
  rw [u.gsys_hasMHS.dual.F_eq, gauge_tateAction.tateTwist_F, v.gsys_F] at a
  exact (v.mem_F _ _).mp (a ⟨x,hx,rfl⟩)

theorem pdWeight (p : SFT.PDPair b j d) (h : i+k = 2*(d:ℤ))
    {r : ℤ} {x : I → ℂ} (hx : x ∈ u.mhs.dual.W r) :
    v.B (pdMatrix u v j d h *ᵥ x) ∈ (pair b).W s ℂ k (r + 2*(d:ℤ)) := by
  have a := (pdMap u v p h).map_W_le (hodgeGauge s) r
  rw [u.gsys_hasMHS.dual.W_eq, gauge_tateAction.tateTwist_W, v.gsys_W] at a
  exact (v.mem_W _ _).mp (a ⟨x,hx,rfl⟩)

#print axioms contraction_evaluation
#print axioms pdMap
#print axioms pdFiltered
#print axioms pdWeight
end AbsoluteHodge.Bridge.Disk.Shore.Compact
