module
public import Bridge.WeightedGrading

/-! Extract the degree-preserving component of an arbitrary splitting.
Naturality on the other leg ensures that the composite is still the identity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds FlagInterpolation
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X : MHS m} {Y : MHS n} {A : Matrix n m ℂ}

def diagonalPart (X : MHS m) (Y : MHS n) (B : Matrix m n ℂ) : Matrix m n ℂ :=
  LinearMap.toMatrix' (Y.internal.lift fun i =>
    (X.internal.proj i).comp (B.mulVecLin.comp (Y.piece i).subtype))

theorem diagonal_mem (B : Matrix m n ℂ) {i : ℤ × ℤ} {y : n → ℂ} (h : y ∈ Y.piece i) :
    diagonalPart X Y B *ᵥ y = X.internal.proj i (B *ᵥ y) := by
  rw [diagonalPart,LinearMap.toMatrix'_mulVec,Y.internal.lift_apply _ h]
  rfl

theorem diagonal_part (B : Matrix m n ℂ) (p : ℤ × ℤ → Prop) :
    (DirectSum.part Y.piece p).map (diagonalPart X Y B).mulVecLin ≤ DirectSum.part X.piece p := by
  apply DirectSum.map_part_le
  rintro i _ ⟨y,hy,rfl⟩
  rw [mulVecLin_apply,diagonal_mem B hy]
  exact X.internal.proj_mem i _

theorem diagonal_flags (B : Matrix m n ℂ) {w : m → ℤ} {v : n → ℤ}
    (x : AdaptedWeight X w) (y : AdaptedWeight Y v) :
    Maps Y.F X.F (diagonalPart X Y B) ∧ Weighted v w (diagonalPart X Y B) := by
  constructor
  · apply push_le.mp
    intro i
    change (Y.F i).map _ ≤ X.F i
    rw [X.F_eq,Y.F_eq]
    exact diagonal_part B _
  apply maps_std.mp
  apply push_le.mp
  intro i
  change (std (-v) i).map _ ≤ std (-w) i
  rw [← x i,← y i,X.W_eq,Y.W_eq]
  exact diagonal_part B _

theorem diagonal_left (h : X.IsHom Y A) {B : Matrix m n ℂ} (e : B * A = 1) :
    diagonalPart X Y B * A = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  generalize (Pi.single j 1 : m → ℂ) = z
  rw [← Matrix.mulVec_mulVec,one_mulVec]
  refine X.internal.induction z ?_ (by simp) ?_
  · intro i x hx
    have hy : A *ᵥ x ∈ Y.piece i := h.triple.map_piece i ⟨x,hx,rfl⟩
    rw [diagonal_mem B hy,Matrix.mulVec_mulVec,e,one_mulVec,X.internal.proj_same hx]
  · intro a b ha hb
    rw [mulVec_add,mulVec_add,ha,hb]

theorem diagonal_right (h : X.IsHom Y A) {B : Matrix m n ℂ} (e : A * B = 1) :
    A * diagonalPart X Y B = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  generalize (Pi.single j 1 : n → ℂ) = z
  rw [← Matrix.mulVec_mulVec,one_mulVec]
  refine Y.internal.induction z ?_ (by simp) ?_
  · intro i y hy
    have nat : Y.internal.proj i (A *ᵥ (B *ᵥ y)) = A *ᵥ X.internal.proj i (B *ᵥ y) :=
      X.internal.proj_natural Y.internal h.triple.map_piece i _
    rw [diagonal_mem B hy,← nat,Matrix.mulVec_mulVec,e,one_mulVec,Y.internal.proj_same hy]
  · intro a b ha hb
    rw [mulVec_add,mulVec_add,ha,hb]

end AbsoluteHodge.Bridge.OrbitFrame
