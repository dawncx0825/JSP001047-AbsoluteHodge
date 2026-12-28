module
public import Bridge.OrbitRealTower
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations

/-! The actual Hodge flag on the marked cover gives the Archimedean chart
of the arithmetic block. The same local system supplies both systems
of generators. -/
@[expose] public noncomputable section
set_option maxHeartbeats 660000
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter Topology Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds MumfordTate.Spec

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

theorem turn_change {V : ArithmeticSystem p W I} (h : V.BettiIntegral)
    (x y : W.Mark) (e : W.loc x = W.loc y) :
    (changeZ h x y e).val.map (Int.castRingHom ℂ) =
      (V.shift x y e).val.map (algebraMap ℚ ℂ) := by
  rw [← changeZ_up h]
  ext i j
  simp

theorem shift_flag {V : HodgeSystem p W I} (h : V.Horizontal)
    (x y : W.Mark) (e : W.loc x = W.loc y) :
    (V.fiber y).F = push ((V.shift x y e).val.map (algebraMap ℚ ℂ)) (V.fiber x).F := by
  funext j
  symm
  apply Submodule.eq_of_le_of_finrank_eq ((V.morph x y e).map_F j)
  let T := (V.shift x y e).val.map (algebraMap ℚ ℂ)
  have ht : IsUnit T := (V.shift x y e).isUnit.map (algebraMap ℚ ℂ).mapMatrix
  let u := LinearEquiv.ofBijective T.mulVecLin
    ⟨mulVec_injective_of_isUnit ht,mulVec_surjective_iff_isUnit.mpr ht⟩
  change finrank ℂ (((V.fiber x).F j).map u.toLinearMap) = _
  rw [LinearEquiv.finrank_map_eq,h.rank_F x y]

variable {C : Cage W} {V : HodgeSystem p C.W I} (h : V.IntegralVariation 0)
    (g : C.Generates V)

local notation "P" => markedLines C

theorem gate_hodge (hi : V.BettiIntegral) {S : Set (I → ℤ)} (v : S)
    (hv : (V.pull C.gate).Keeps v.val) {x : (P).Y} (hx : x ∈ (P).landing) :
    (fun j => ((lineBell C hi S).note v x j : ℂ)) ∈ (V.fiber (above C x)).F 0 := by
  let y := C.gate.lift ((P).base x)
  let z := above C x
  let e := aux_loc C hx
  change (fun j => (noteAt C hi S v x j : ℂ)) ∈ _
  rw [noteAt_eq C hi S v hx]
  have he : (fun j => ((changeZ hi y z e).val.mulVec v.val j : ℂ)) =
      (V.shift y z e).val.map (algebraMap ℚ ℂ) *ᵥ fun j => (v.val j : ℂ) := by
    rw [← turn_change hi]
    exact funext ((Int.castRingHom ℂ).map_mulVec _ _)
  rw [he]
  exact (V.morph y z e).map_F 0 ⟨_,(hv.hodge ((P).base x)).2.2,rfl⟩

theorem line_analytic (f : ℂ → (P).Y) (z : ℂ)
    (hb : ∀ᶠ w in 𝓝 z, (P).base (f w) = (P).base (f z))
    (ha : AnalyticAt ℂ ((P).z ∘ f) z) (b : C.W.A) :
    AnalyticAt ℂ (fun w => C.W.loc (above C (f w)) b) z := by
  let u (w : ℂ) : C.B →+* ℂ := (C.W.loc (above C (f w))).toRingHom
  refine family_poly_localize (Submonoid.powers C.divisor) u (fun v => AnalyticAt ℂ v z)
    (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.mul)
    (fun _ _ a d e => a.div d (e z)) (fun a => ?_) ?_ b
  · rw [← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
    have eq : (fun w => W.loc ((P).base (f z)) a) =ᶠ[𝓝 z] fun w => u w (algebraMap W.A _ a) := by
      filter_upwards [hb] with w hw
      rw [← hw]
      exact DFunLike.congr_fun (above_base C (f w)).symm a
    exact analyticAt_const.congr eq
  · change AnalyticAt ℂ (fun w => C.W.loc (above C (f w)) C.w) _
    simpa only [above_w,Function.comp_def] using ha

def realChart (B : Pairing I) : ArchChart (markedOfVariation h g) where
  B _ := B
  F x := (V.fiber (above C x)).F

theorem chart_plays {B : Pairing I} (hp : V.Polar 0 B) :
    ∀ᶠ N : ℕ in atTop, (realChart h g B).Plays N := by
  obtain ⟨a,ha⟩ := (V.fiber C.W.zero).opposed.topF
  obtain ⟨b,hb⟩ := (V.fiber C.W.zero).opposed.botF
  filter_upwards [eventually_ge_atTop (a.natAbs + b.natAbs)] with N hn
  refine ⟨fun x => hp.anti _,fun x => ?_,IsLocallyConstant.const _,?_,?_,?_,?_⟩
  · let y := above C x
    have ht : (V.fiber y).F a = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [h.horizontal.rank_F y C.W.zero,ha,finrank_top]
    have hl : (V.fiber y).F b = ⊥ := by
      rw [← Submodule.finrank_eq_zero,h.horizontal.rank_F y C.W.zero,
        Submodule.finrank_eq_zero,hb]
    have anti := (V.fiber y).opposed.antiF
    exact ⟨anti,top_unique (ht ▸ anti (show -(N:ℤ) ≤ a by omega)),
      bot_unique (hl ▸ anti (show b ≤ (N:ℤ)+1 by omega))⟩
  · intro x y e
    change B.Isom ((changeZ h.bettiIntegral _ _ (overlap C e)).val.map (Int.castRingHom ℂ))
    rw [turn_change]
    exact hp.isom _ _ _
  · intro x y e
    unfold MarkedBlock.turn
    change _ = push ((changeZ h.bettiIntegral _ _ (overlap C e)).val.map (Int.castRingHom ℂ)) _
    rw [turn_change]
    exact shift_flag h.horizontal _ _ _
  · intro f z hc hb ha
    exact h.horizontal (above C ∘ f) z ((above_cont C).continuousAt.comp hc)
      (line_analytic (C := C) f z hb ha)
  · intro x hx hot
    cases hot with
    | false =>
      intro i
      exact gate_hodge (V := V) (C := C) h.bettiIntegral
        (S := {v | (V.pull C.gate).Guards v}) i i.property.keeps hx
    | true =>
      intro i
      have hd : V.dual.BettiIntegral := Tool.dual.betti h.bettiIntegral h.bettiIntegral
      have he := gate_hodge (V := V.dual) (C := C) hd
        (S := {v | (V.dual.pull C.gate).Keeps v}) i i.property hx
      change _ ∈ (V.fiber _).dual.F 0 at he
      rw [MHS.dual_F,sub_zero,mem_dotPerp] at he
      exact he

end AbsoluteHodge.Bridge.Disk
