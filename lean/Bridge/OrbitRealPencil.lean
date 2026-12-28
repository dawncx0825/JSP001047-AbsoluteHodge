module
public import Bridge.OrbitRealGenerate

/-! The Picard--Lefschetz linear argument in a single marked fiber.
The local operators need not generate the entire vertical monodromy
group. An embedded pencil with zero common fixed space suffices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds PeriodBounds.MarkedSystems

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : HodgeSystem p C.W ι}

structure Pencil (C : Cage W) (A : ArithmeticSystem p C.W ι) (J : Type) where
  T : J → GL ι ℚ
  loop : ∀ i, C.Orbit A C.W.zero (T i)
  line : ∀ i, ∃ δ : ι → ℚ, ∀ x, (T i).val *ᵥ x - x ∈ ℚ ∙ δ
  conjugate : ∀ i j, ∃ g, C.Orbit A C.W.zero g ∧ T j * g = g * T i
  fixed : ∀ x : ι → ℚ, (∀ i, (T i).val *ᵥ x = x) → x = 0

namespace Pencil
variable {J : Type} {A : ArithmeticSystem p C.W ι}
    (P : Pencil C A J) {L : Submodule ℚ (ι → ℚ)}
    (hl : ∀ g, C.Orbit A C.W.zero g → ∀ v ∈ L, g.val *ᵥ v ∈ L)

include hl in
theorem differences (hn : L ≠ ⊥) (j : J) (w : ι → ℚ) :
    (P.T j).val *ᵥ w - w ∈ L := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i,hi⟩ := not_forall.mp (mt (P.fixed x) hne)
  obtain ⟨δ,hd⟩ := P.line i
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hd x)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact hi (sub_eq_zero.mp hc.symm)
  have hδ : δ ∈ L := (L.smul_mem_iff hc0).mp (hc.symm ▸ L.sub_mem (hl _ (P.loop i) x hx) hx)
  obtain ⟨g,hg,eq⟩ := P.conjugate i j
  obtain ⟨y,rfl⟩ := mulVec_surjective_iff_isUnit.mpr g.isUnit w
  have e : (P.T j).val * g.val = g.val * (P.T i).val := congrArg Units.val eq
  rw [mulVec_mulVec,e,← mulVec_mulVec,← mulVec_sub]
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hd y)
  exact hl g hg _ (ha ▸ L.smul_mem a hδ)

variable (Q : Pencil C V.toArithmeticSystem J)

theorem top (h : V.IntegralVariation 0)
    (d : ∀ j x, (Q.T j).val *ᵥ x - x ∈ L) : L = ⊤ := by
  obtain ⟨B,hB⟩ := h.polar
  obtain ⟨M,hM,hu⟩ := rational_polarization hB
  have hb : dotPerp L = ⊥ := by
    refine bot_unique ?_
    intro v hv
    obtain ⟨u,rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu v
    suffices u = 0 by rw [this,mulVec_zero]; exact zero_mem _
    apply Q.fixed
    intro j
    obtain ⟨y,e,_,he,_⟩ := Cage.orbit_iff_mark.mp (Q.loop j)
    have eq := rational_shift hB hM y C.W.zero e
    change (V.shift y C.W.zero e)⁻¹.valᵀ * M = M * (V.shift y C.W.zero e).val at eq
    rw [he] at eq
    apply mulVec_injective_iff_isUnit.mpr hu
    rw [mulVec_mulVec,← eq,← mulVec_mulVec,mulVec_transpose]
    funext i
    have z := mem_dotPerp.mp hv _ (d j ((Q.T j)⁻¹.val *ᵥ Pi.single i 1))
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec,dotProduct_sub,dotProduct_mulVec,
      dotProduct_single_one,dotProduct_single_one] at z
    exact (sub_eq_zero.mp z).symm
  apply Submodule.eq_top_of_finrank_eq
  have hd := finrank_add_finrank_dotPerp L
  rw [hb,finrank_bot,add_zero] at hd
  simpa using hd

include Q in
theorem irred (h : V.IntegralVariation 0) : IrredAtHome C V.toArithmeticSystem :=
  fun _ hL hn => Q.top h (Q.differences hL hn)

end Pencil
end AbsoluteHodge.Bridge.Disk
