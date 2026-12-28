module
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Artin
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOpPull
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Transport
public import Bridge.Unconditional

/-! The unit class has the same étale image at all places. Use this
instead of external product compatibility to read Artin permutations.
The matrix calculations specialize EtArtin from openai/math 25d68c07. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory
open OAI.NumberTheory.Transcendence Groups Cell MumfordTate MumfordTate.Spec

section
variable {k : Type} [Field k] {s : k →+* ℂ}
abbrev unitAlong {l : Type} [Field l] (u : l →+* k) :
    Along (𝟙_ (Cell (SchFT k))) (𝟙_ (Cell (SchFT l))) (Sp.map u) :=
  Along.singleCart (SFT.Cart.base (Sp.map u))

lemma unitAlong_pullMat {l : Type} [Field l] (u : l →+* k)
    {s' : l →+* ℂ} (e : s.comp u = s') :
    (unitAlong u).pullMat e (unitBBasis s') (unitBBasis s) = 1 := by
  ext ⟨⟩ ⟨⟩
  rw [Along.pullMat, LinearMap.toMatrixOver_apply, unitBBasis_apply]
  erw [Along.pullB_unitB, ← unitBBasis_apply s ()]
  simp


end
variable (p : Nat.Primes)
local instance (l : Nat.Primes) : Fact l.val.Prime := ⟨l.2⟩

theorem unit_rat_slot [ArtinKit] [Geo.Comparison] (s : ℚ →+* ℂ) (σ : GQ) :
    (𝟙_ (Cell (SchFT ℚ))).etTransC p σ (unitBBasis s) (unitBBasis s) = 1 := by
  obtain ⟨τ,rfl⟩ := galCRes_surjective σ
  let g : GalAt s := ⟨τ,fun x => DFunLike.congr_fun (Subsingleton.elim
    (τ.toRingHom.comp s) s) x⟩
  let d := unitAlong (algebraMap ℚ ℂ)
  let r := unitFrames s
  have ht (t : ℂ →+* ℂ) := Geo.hol_pt_comp (Subsingleton.elim
    (t.comp (algebraMap ℚ ℂ)) s)
  have h := d.expresses_etAt r p g (ht (.id ℂ)) (ht τ.toRingHom) (fun _ => rfl)
  have hli := (r.b.formsBasis.map_bc ((Cell.Along.isCart_singleCart
    (SFT.Cart.base (Sp.map (algebraMap ℚ ℂ)))).isBC_etLift p 0 (ht τ.toRingHom))).linearIndependent
  have eq : r.etAt p g = 1 := by
    apply Units.ext
    apply h.unique _ hli
    apply (Expresses.one _).congr_left
    intro i
    let V := SFT.base (Sp ℂ)
    rw [Cell.Along.etLift_apply,Cell.Along.etLift_apply]
    change (Cell.single V).BET _ _ _ _ = (Cell.single V).BET _ _ _ _
    apply (singleETX (SFT.forget _) p 0 V).injective
    simp only [r,unitFrames_b_apply,d,unitAlong]
    erw [Cell.Along.pullB_unitB,Cell.Along.pullB_unitB]
    erw [BET_single_const _ _ V _ (singleB_unitB ..), BET_single_const _ _ V _ (singleB_unitB ..)]
  rw [Frames.etAt_eq_etTrans r p g .rat] at eq
  exact (congrArg (GeneralLinearGroup.map (Arith.Local.stdEmb p)) eq).trans (map_one _)

variable {k : Type} [Field k] {s t : k →+* ℂ} [ArtinKit] [Geo.Comparison]

theorem unit_transfer (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ x, σ (hs.lift x) = ht.lift x) :
    (𝟙_ (Cell (SchFT k))).etTransC p σ (unitBBasis s) (unitBBasis t) = 1 := by
  have : CharZero k := s.charZero
  let s' := algebraMap ℚ ℂ
  have e := etTransC_along p hs ht h (unitAlong (algebraMap ℚ k))
    (Subsingleton.elim ..) (Subsingleton.elim ..)
    (unitBBasis s') (unitBBasis s) (unitBBasis s') (unitBBasis t)
  rw [unitAlong_pullMat, unitAlong_pullMat, Matrix.one_mul, Matrix.mul_one] at e
  rw [← Units.ext e]
  exact unit_rat_slot p s' σ

variable (k) [NumberField k] [DecidableEq (k →+* ℂ)]

theorem artin_slots (s : ℚ →+* ℂ) (σ : GalC) (t j) :
    (artin k).etTransC p (galCRes σ) (artinFrames k s).b (artinFrames k s).b
      (σ.toRingHom.comp t) j = if t = j then 1 else 0 := by
  have ht : LandsIn t qbar := .qbar_of_alg
  have ht' : LandsIn (σ.toRingHom.comp t) qbar := .qbar_of_alg
  have h (x) : galCRes σ (ht.lift x) = ht'.lift x :=
    Subtype.ext (galCRes_coe σ _)
  have e := etTransC_along p ht ht' h (artinPt k)
    (Subsingleton.elim ..) (Subsingleton.elim ..)
    (artinFrames k s).b (unitFrames t).b (artinFrames k s).b (unitFrames _).b
  erw [unit_transfer p ht ht' h, Units.val_one, Matrix.one_mul] at e
  have := congr_fun (congr_fun e ()) j
  simpa [Matrix.mul_apply, artinPt_pullMat] using this

end AbsoluteHodge.Bridge
