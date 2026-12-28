module
public import Bridge.OrbitRealChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.MarkedBranch

/-! Integer notes in the arithmetic torsors. One assignment on the
algebraic points serves all embeddings in all packets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds PeriodBounds.SchwarzBounds
variable [Digit] {W : Hall} {I : Type} [Fintype I] [DecidableEq I]

section Torsor
variable {R G : Type} [CommRing R] [Group G] (T : Torsor R G)
    {x : R →+* ℂ} (s : Sol x T)

omit [Digit] in
theorem push_frame_unique {a b : G} (e : T.push a s.toRingHom = T.push b s.toRingHom) : a = b :=
  (T.bijective_pushSol s).1 (show T.pushSol a s = T.pushSol b s from by
    ext t; exact DFunLike.congr_fun e t)

open Classical in
def frameGauge (r : T →+* ℂ) : G :=
  if h : ∃ a, T.push a r = s.toRingHom then h.choose else 1

omit [Digit] in
theorem frameGauge_spec {r : T →+* ℂ} {g : G} (e : T.push g r = s.toRingHom) :
    frameGauge T s r = g := by
  have h := show ∃ a, T.push a r = s.toRingHom from ⟨_,e⟩
  rw [frameGauge,dite_eq_left h]
  apply inv_injective
  apply push_frame_unique T s
  calc
    _ = r := (congrArg (T.push h.choose⁻¹) h.choose_spec.symm).trans
      (by rw [← T.push_mul,inv_mul_cancel,T.push_one])
    _ = _ := by rw [← e,← T.push_mul,inv_mul_cancel,T.push_one]

omit [Digit] in
theorem frameGauge_product (σ : ℂ →+* ℂ) (r : T →+* ℂ)
    (g u : G) (h : T.push g (σ.comp r) = T.push u (σ.comp s.toRingHom)) :
    g = u * frameGauge T s r := by
  rw [← inv_mul_eq_iff_eq_mul]
  symm
  apply frameGauge_spec
  have he := congrArg (T.push u⁻¹) h
  rw [← T.push_mul,← T.push_mul,inv_mul_cancel,T.push_one] at he
  ext z
  exact σ.injective (DFunLike.congr_fun he z)
end Torsor

section Integral
variable {V : ArithmeticSystem Digit.val W I} {int : V.Integral}
    (fr : ArithmeticSystem.TorsorFrame int)

theorem transport_frame (n : ℕ) (s t : W.Mark) (σ : ℂ →+* ℂ) (e : ∀ a, σ (W.loc s a) = W.loc t a) :
    (fr.T n).push (ArithmeticSystem.toDigitRing n (int.trZ s t (W.via σ e)))
      (σ.comp (fr.frame n s).toRingHom) = (fr.frame n t).toRingHom := by
  have ht := congrArg (fun u => u.toRingHom) (fr.tr_frame n s t (W.via σ e))
  rw [Torsor.pushSol_toRingHom,Hall.sol_via] at ht
  exact ht

theorem guards_mod (int : V.Integral) (n : ℕ) (s t : W.Mark) (r : W.Route (W.loc s) (W.loc t))
    (v : I → ℤ) (h : (V.tr s t r).val *ᵥ (fun j => (v j : ℚ_[Digit.val])) =
      fun j => (v j : ℚ_[Digit.val])) :
    (ArithmeticSystem.toDigitRing n (int.trZ s t r)).val *ᵥ (fun j => (v j : DigitRing n)) =
      fun j => (v j : DigitRing n) := by
  let w := fun i => (v i : ℤ_[Digit.val])
  have e : (int.trZ s t r).val *ᵥ w = w := by
    funext i
    apply Subtype.ext
    change algebraMap ℤ_[Digit.val] ℚ_[Digit.val] (((int.trZ s t r).val *ᵥ w) i) = algebraMap ℤ_[Digit.val] ℚ_[Digit.val] (w i)
    rw [← int.up_trZ] at h
    rw [RingHom.map_mulVec]
    simp only [Function.comp_def,map_intCast,w]
    exact congrFun h i
  funext i
  have he := congrArg (PadicInt.toZModPow (p := Digit.val) n) (congrFun e i)
  simp only [RingHom.map_mulVec,Function.comp_def,map_intCast,w] at he
  exact he

end Integral
end AbsoluteHodge.Bridge.Disk
