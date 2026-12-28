module
public import Bridge.OrbitRealCuts
public import Bridge.OrbitRealLocus
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-! The coordinate morphism from the cage lands in the principal
open and its auxiliary section is the rational point one. -/
@[expose] public noncomputable section
set_option maxHeartbeats 485000
namespace AbsoluteHodge.Bridge.Disk.Cuts
open AlgebraicGeometry CategoryTheory Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Ambient.Centered

variable {H : Hall} {C : Cage H} {p : ℚ[X]} (h : Cuts p C)

theorem unit {a : H.A} (ha : ∀ x : H.Pt, x a ≠ 0) : IsUnit a := by
  by_contra hn
  obtain ⟨m,hm,le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {a}) (mt Ideal.span_singleton_eq_top.mp hn)
  obtain ⟨φ,e⟩ := Groups.exists_algHom_ker H.E ℂ hm
  apply ha ⟨φ.toRingHom,φ.commutes⟩
  change φ a = 0
  rw [← RingHom.mem_ker,e]
  exact le (Ideal.subset_span (Set.mem_singleton _))

theorem eval_hom {K : Type} [CommRing K] [Algebra ℚ K] (x : K →+* ℂ) (w : K) :
    x.comp (aeval (R := ℚ) w).toRingHom = (aeval (x w)).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      aeval_C]
    exact DFunLike.congr_fun (Subsingleton.elim (x.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)) r
  · simp

def stage (C : Cage H) : Sp C.W.A ⟶ Sp ℚ[X] :=
  Sp.map (aeval (R := ℚ) C.w).toRingHom

def one : Sp ℚ ⟶ Sp ℚ[X] := Sp.map (evalRingHom 1)
def base (H : Hall) : Sp H.A ⟶ Sp ℚ := Sp.map (algebraMap ℚ H.A)

theorem one_cx : one.pt MumfordTate.M.ratCx = evaluate 1 := by
  unfold one evaluate
  rw [Sp.map_pt]
  apply congrArg Sp.pt
  apply Polynomial.ringHom_ext <;> simp

theorem read (x : C.W.Pt) :
    (stage C).pt (C.W.seat x) = evaluate (x C.w) := by
  unfold stage evaluate
  change (Sp.map _).pt (Sp.pt x.toRingHom) = _
  rw [Sp.map_pt,Sp.toRingHom_pt,eval_hom]
  rfl

include h in
theorem regular (z : Sp C.W.A) : IsUnit (Sp.raw p (stage C z)) := by
  have e : IsUnit (aeval C.w p) := by
    refine unit (H := C.W) ?_
    intro x
    have hn := (h.free (C.baseHom.pt x) (x C.w)).mpr (C.pt_clear x)
    have he := DFunLike.congr_fun (eval_hom x.toRingHom C.w) p
    exact fun hz => hn (he.symm.trans hz)
  unfold stage
  rw [← Scheme.Hom.isUnit_rawMap,Sp.rawMap_map]
  rw [Sp.raw_unit_iff]
  exact fun hz => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz e)

include h in
theorem gate : Sp.map C.gate.ψ ≫ stage C = base H ≫ one := by
  have g : C.gate.ψ = C.retraction := congrArg Hom.ψ C.gate_toHom
  rw [g,stage,base,one,← Sp.map_comp,← Sp.map_comp]
  apply congrArg Sp.map
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
      coe_evalRingHom,eval_C]
    exact DFunLike.congr_fun
      (Subsingleton.elim (C.retraction.comp (algebraMap ℚ C.B)) (algebraMap ℚ H.A)) r
  · simp
    exact C.retraction_w.trans h.aux

end AbsoluteHodge.Bridge.Disk.Cuts
