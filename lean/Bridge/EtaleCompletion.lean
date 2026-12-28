module
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-! Adapted from OpenAI/math 25d68c07, Transcendence/Deep/Artin/Cross.lean,
through BETIsoZ_eq. We give the comparison maps separate names so that this
file can coexist with the full product comparison. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Cell
open AlgebraicGeometry OAI.NumberTheory.Transcendence.Deep
variable [ArtinKit] {K : Type} [Field K] [IsAlgClosed K]
    (X : Cell (SchFT K)) (s : (Sp K).pt ℂ) (p : ℕ) [Fact p.Prime] (i : ℤ)

def jspBETIsoZ : X.HB s ℤ_[p] i ≃ₗ[ℤ_[p]] X.ETZ p i :=
  (X.isBaseChange_castB s i ℤ ℤ_[p]).equiv.symm.trans
    (X.isBaseChange_BETZ s p i).equiv

def jspBETIso : X.HB s ℚ_[p] i ≃ₗ[ℚ_[p]] X.ET p i :=
  (X.isBaseChange_castB s i ℚ ℚ_[p]).equiv.symm.trans
    (X.isBaseChange_BET s p i).equiv

lemma jspBETIsoZ_castB (x) :
    X.jspBETIsoZ s p i (X.castB s i ℤ ℤ_[p] x) = X.BETZ s p i x := by
  let e := (X.isBaseChange_castB s i ℤ ℤ_[p]).equiv
  let f := (X.isBaseChange_BETZ s p i).equiv
  change f (e.symm (X.castB s i ℤ ℤ_[p] x)) = _
  exact (congrArg f ((X.isBaseChange_castB s i ℤ ℤ_[p]).equiv_symm_apply x)).trans
    (((X.isBaseChange_BETZ s p i).equiv_tmul 1 x).trans (one_smul _ _))

lemma jspBETIso_castB (x) :
    X.jspBETIso s p i (X.castB s i ℚ ℚ_[p] x) = X.BET s p i x := by
  rw [jspBETIso, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply,
    IsBaseChange.equiv_tmul, one_smul]

attribute [irreducible] jspBETIsoZ jspBETIso

lemma jspBETIso_castB_int (x) :
    X.jspBETIso s p i (X.castB s i ℤ ℚ_[p] x) = (X.etTower p i).toRat (X.BETZ s p i x) := by
  rw [← X.castB_castB s i ℤ ℚ ℚ_[p], jspBETIso_castB, BET_castB]

lemma jspBETIso_toRat (x) :
    X.jspBETIso s p i (X.castB s i ℤ_[p] ℚ_[p] x) =
      (X.etTower p i).toRat (X.jspBETIsoZ s p i x) := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [castB_castB, jspBETIso_castB_int, jspBETIsoZ_castB]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, LinearMapClass.map_smul_of_tower, hx, map_smul, map_smul]

lemma EB_jspBETIsoZ (x) (n : ℕ) :
    X.EB s (ZMod (p^n)) i ((X.jspBETIsoZ s p i x) n) =
      X.castB s i ℤ_[p] (ZMod (p^n)) x := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [castB_castB, jspBETIsoZ_castB, EB_BETZ]
  | add x y hx hy =>
    rw [map_add, map_add, ATower.Lim.add_apply, map_add, hx, hy]
  | smul a x hx =>
    rw [map_smul, map_smul, ATower.Lim.smul_apply, EB_smul, hx]

lemma jspBETIsoZ_eq (x y) :
    X.jspBETIsoZ s p i x = y ↔
      ∀ n : ℕ, X.EB s (ZMod (p^n)) i (y n) = X.castB s i ℤ_[p] (ZMod (p^n)) x := by
  refine ⟨by rintro rfl; exact EB_jspBETIsoZ X s p i x, fun h => ATower.Lim.ext fun n => ?_⟩
  exact (ArtinKit.EB X s (p^n) i).1 ((X.EB_jspBETIsoZ s p i x n).trans (h n).symm)

end OAI.NumberTheory.Transcendence.Cell
