module
public import Bridge.PolarReindex
public import Bridge.OrbitRealCycle
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems
open scoped Kronecker

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Unique J] {p : ℕ} [Fact p.Prime] {V : HodgeSystem p W I} {U : HodgeSystem p W J}

theorem extend_antipodal {M : MHS I} {N : MHS J} {B : Pairing I}
    (a : Antipodal B 0 M.F) (h : N.W 0 = ⊤ ∧ N.F 0 = ⊤) :
    Antipodal (extendForm J B) 0 (M.tens N).F := by
  apply transport_antipodal (D := extendForm J B) a rfl (repeatComplex I J) (fun _ => rfl)
  · intro x y
    change star (fun i : I × J => x i.1) ⬝ᵥ
      ((B.Q ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ (fun i : I × J => y i.1)) =
      star x ⬝ᵥ (B.Q *ᵥ y)
    simp [mulVec,dotProduct,Fintype.sum_prod_type]
  · intro k x
    rw [(repeat_filtrations M h k).2,Submodule.mem_map_equiv]
    simp

theorem extend_polar {B : Pairing I} (a : V.Polar 0 B) (b : U.BettiIntegral)
    (h : ∀ x, (U.fiber x).W 0 = ⊤ ∧ (U.fiber x).F 0 = ⊤) :
    (V.tensor U).Polar 0 (extendForm J B) where
  weight x k := by
    change ((V.fiber x).tens (U.fiber x)).W k = _
    rw [(repeat_filtrations _ (h x) k).1,a.weight]
    split
    · rw [Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (repeatComplex I J).surjective
    · rw [Submodule.map_bot]
  rational := extend_rational a
  isom := extend_isometry a b
  anti x := extend_antipodal (M := V.fiber x) (a.anti x) (h x)

omit [Unique J] in
theorem tensor_lattice (u : V.Integral) (v : U.Integral) : (V.tensor U).Integral := by
  intro x y e
  obtain ⟨g,hg⟩ := u x y e
  obtain ⟨k,hk⟩ := v x y e
  exact ⟨glTens (g,k),by rw [map_glTens,hg,hk]; rfl⟩

omit [Unique J] in
theorem tensor_betti (u : V.BettiIntegral) (v : U.BettiIntegral) : (V.tensor U).BettiIntegral := by
  intro x y e
  obtain ⟨g,hg⟩ := u x y e
  obtain ⟨k,hk⟩ := v x y e
  exact ⟨glTens (g,k),by rw [map_glTens,hg,hk]; rfl⟩

theorem extend_variation (h : V.IntegralVariation 0) (b : U.BettiIntegral) (u : U.Integral)
    (t : U.Horizontal) (z : ∀ x, (U.fiber x).W 0 = ⊤ ∧ (U.fiber x).F 0 = ⊤) :
    (V.tensor U).IntegralVariation 0 := by
  obtain ⟨B,a⟩ := h.polar
  exact ⟨tensor_lattice h.integral u,tensor_betti h.bettiIntegral b,h.horizontal.tensor t,
    _,extend_polar a b z⟩

end AbsoluteHodge.Bridge.Disk
