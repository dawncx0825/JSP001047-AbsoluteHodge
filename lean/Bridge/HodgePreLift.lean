module
public import Bridge.HodgePreProjective
public import Bridge.SpreadLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed

/-! Strictness on the original fiber and the rational fixed-part splitting
on an algebraic fiber together give a Hodge lift on a compactification. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic
open AbsoluteHodge.Polar FixedRows

variable {k K : Type} [Field k] [Field K] {X T : QP k} {Y : QP K} {r : k →+* K}
    (b : k →+* Qbar) (p : ℕ)
local notation "m" => (2*(p:ℤ))

theorem plate_hodge_lift (hX : X.Proj) (hT : T.Proj) (u : T ⟶ X.bc (.id k))
    (w : (X.B (arch b) ℚ).slice m)
    (hw : (u.B (arch b) ℂ) (inflateN _ ℂ m (emb ℂ w)).val ∈ (T.MH (arch b)).F p) :
    ∃ v : (X.B (arch b) ℚ).slice m, emb ℂ v ∈ (X.realizeN b m).F p ∧
      u.B (arch b) ℚ v.val = u.B (arch b) ℚ w.val := by
  let f := (bPull (u.pt (arch b)).hom.continuous ℚ).sliceQ m
  have hf : Inter (weightZero X b p) (weightZero T b p) f :=
    (((u.hom_seat_slice b m).comp (X.hom_bc_seatN (.id k) b m)).twist p).gal.filter_mono
      (nhds_le_seat b)
  have hw' : emb ℂ (f w) ∈ (T.realizeN b m).F p := by
    apply (T.mem_realizeN_F b m p _).mpr
    rw [inflateN_emb] at hw ⊢
    change bPull (u.pt (arch b)).hom.continuous ℂ
      (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom w.val) ∈ _ at hw
    rw [bPull_bCoeff] at hw
    exact hw
  obtain ⟨v,hv,e⟩ := FixedRows.lift (tests_projective X b p hX) (tests_projective T b p hT)
    hf (f w) ((fix_iff T b p hT _).mpr (hodge_weightZero T b p hw')) ⟨w,rfl⟩
  refine ⟨v,?_,congrArg Subtype.val e⟩
  have h : emb ℂ v ∈ (weightZero X b p).F 0 := (fix_iff X b p hX v).mp hv
  simpa only [weightZero, twist_F, zero_add] using h

theorem plate_restrict_strict (t : K →+* ℂ)
    (g : Y ⟶ X.bc r) (u : T ⟶ X.bc (.id k))
    (h : ∀ w w' : X.B (t.comp r) ℂ, g.B t ℂ w = g.B t ℂ w' →
      u.B (t.comp r) ℂ w = u.B (t.comp r) ℂ w')
    (w : X.B (t.comp r) ℂ) (hw : g.B t ℂ w ∈ (Y.MH t).F p) :
    u.B (t.comp r) ℂ w ∈ (T.MH (t.comp r)).F p := by
  have strict := (QP.MH_pull g t).strict ((X.bc r).MH_good t) (Y.MH_good t) (_root_.map_add _)
  obtain ⟨v,hv,ev⟩ := strict.lifts_f p w hw
  rw [← h v w ev]
  exact (QP.MH_pull u _).f _ hv

theorem lift_at_arch (hX : X.Proj) (hT : T.Proj) (u : T ⟶ X.bc (.id k))
    (s : k →+* ℂ) (hs : s = arch b)
    (w : (X.B s ℚ).slice m)
    (hw : (u.B s ℂ) (inflateN _ ℂ m (emb ℂ w)).val ∈ (T.MH s).F p) :
    ∃ v : (X.B s ℚ).slice m,
      (inflateN _ ℂ m (emb ℂ v)).val ∈ (X.MH s).F p ∧
      u.B s ℚ v.val = u.B s ℚ w.val := by
  subst s
  obtain ⟨v,hv,e⟩ := plate_hodge_lift b p hX hT u w hw
  exact ⟨v,(X.mem_realizeN_F b m p _).mp hv,e⟩

end AbsoluteHodge.Bridge
