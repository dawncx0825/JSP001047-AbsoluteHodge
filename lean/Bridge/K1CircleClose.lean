module
public import Bridge.K1CircleTrail
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProofs

/-! The ordered product is close to its full-rank shear in the
Betti frame. Transfer both estimates back to the arithmetic labels. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric Filter Equiv Matrix ArithmeticLayout AnnularComparison
open scoped Alphabet Matrix.Norms.L2Operator

lemma transfer_error {X : Type} [Fintype X] [DecidableEq X]
    {A B : GL X ℂ} {g p : Perm X} (h : B = pm ℂ g * A * (pm ℂ g)⁻¹) :
    ‖A.val - (g⁻¹ * p * g).pmat ℂ‖ = ‖B.val - p.pmat ℂ‖ := by
  have e : A = (pm ℂ g)⁻¹ * B * pm ℂ g := by
    rw [h,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
  rw [e,Units.val_mul,Units.val_mul, ← map_inv,pm_val,pm_val,pmat_mul_perm,pmat_mul_perm]
  rw [← sub_mul,← mul_sub]
  change ‖g.symm.pmat ℂ * _ * g.symm.symm.pmat ℂ‖ = _
  rw [← reindex_pmat]
  exact l2_opNorm_submatrix_equiv ..

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V} {ι : Type}

def shear (L : WindingLayout B a) (t : Tent V) (l : ι → ℕ) (v : ι) (d : ℕ) :=
  Jet.bidir (beatMap L l v d (L.rack.sweep false (t.matrices B)))

lemma sharp_shear (L : WindingLayout B a) (t : Tent V) (β : Perm L.X)
    (l : ι → ℕ) (v : ι) (d : ℕ) :
    L.sharp t β l v d = (L.turn β l v d)⁻¹ * shear L t l v d * L.turn β l v d := by
  have e : pageSector l (Fin d) (fun b => L.rack.sweep false
      (cond b (-(t.matrices B)) (t.matrices B))) v = shear L t l v d := by
    apply Equiv.ext
    rintro ⟨x,(_|_),y⟩
    · rfl
    · rw [pageSector,sector_apply]
      dsimp only [Bool.cond_true]
      rw [L.rack.sweep_neg]
      rfl
  rw [← e]
  rfl

def BeatControl (m : L.LoopData t e) (H : ℝ) : Prop :=
  ∀ {i : I} {p : a.Choice i} {u : t.Seat} {c : B.Cast p u},
    OnCircle c → a.Acts p t.g → q u.z = t.g.c →
    ∀ {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
      let A := (L.betti c).play m.kits t.normalize t.C l v d
      let g := shear L t l v d
      ‖A.val - g.pmat ℂ‖ ≤ H * Real.exp (-(d:ℝ)) ∧
      ‖A⁻¹.val - (g⁻¹).pmat ℂ‖ ≤ H * Real.exp (-(d:ℝ))

lemma beat_control [Finite I] (m : L.LoopData t e) (valid : m.Valid)
    (ad : a.AdmissibleStage t.m) (norm : t.normalize = true)
    (hr : t.rs < t.m.size) (cut : ShortCut t.C) :
    ∃ H : ℝ, 0 < H ∧ BeatControl m H := by
  obtain ⟨K,pos,steps⟩ := short_beats m valid.ready ad norm hr cut
  obtain ⟨N,len⟩ := (eventually_all.mpr fun w : Sigma B.rank =>
    eventually_ge_atTop (t.g.len (B.key w.1) w.2)).exists
  obtain ⟨H,posH,err⟩ := Jet.LoopError.holds K pos.le (tourBound (Sigma B.rank) N)
  refine ⟨H,posH,?_⟩
  intro i p u c hc acts hz ι l v d
  have short := steps hc acts hz l v d
  have forward := beat_trail m hc pos short len false
  have backward := beat_trail m hc pos short len true
  simp only [stop,ite_true,L.rack.sweep_neg,map_inv] at backward
  have close := err (Nat.cast_nonneg d) forward backward
  exact ⟨close.1,close.2.1⟩

end AbsoluteHodge.Bridge.K1

