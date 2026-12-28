module
public import Bridge.OrbitRealDelta
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble

/-! A finite set of loops suffices. Pull back the relative monodromy
along an arbitrary curve capturing those loops, then restrict to the
nonambient part of ordinary cohomology. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Path.Homotopic.Quotient
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems Betti Curves

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

theorem sharp_loops {P : VanPacket X (B × ℂ)} {s : B} {d : ℕ} {N : Set (P.PB s)}
    (h : P.SharpPencil s d N) (odd : Odd d)
    (a : P.good) [Module.Finite ℚ (P.E ℚ d a)] :
    ∃ n : ℕ, ∃ γ : Fin n → πpath a a, SharpVariation (P.tr ℚ d ∘ γ) :=
  (h.sharp (.inl odd) a).finite

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : HodgeSystem p C.W ι}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    (P : VanPacket X B) {a : P.good} {n : ℤ} {J : Type}
    {γ : J → πpath a a} (g : C(S,P.good)) (t : S)

/-- The capture argument of MumfordTate.M.MonoTicket.passSharp, with the
base point and target transport kept explicit. -/
theorem captured_sharp (sharp : SharpVariation (P.tr ℚ n ∘ γ)) (cap : Captures g γ) :
    SharpVariation (fun q : πpath t t => P.tr ℚ n (q.map g)) := by
  obtain ⟨b,r,h⟩ := cap
  let l : πpath t b := .mk (PathConnectedSpace.somePath ..)
  let u := (l.map g).trans r.symm
  apply sharp.transport _ (P.tr ℚ n u)
  intro j
  obtain ⟨q,hq⟩ := h j
  refine ⟨l.trans (q.trans l.symm),fun y => ?_⟩
  apply (P.tr ℚ n r).injective
  rw [Function.comp_apply,← P.tr_trans_apply ℚ n (γ j),← hq]
  simp [u]

theorem irred_slice (h : V.IntegralVariation 0)
    (sharp : SharpVariation (P.tr ℚ (n+1) ∘ γ)) (cap : Captures g γ)
    (f : (ι → ℚ) →ₗ[ℚ] cohom ℚ (P.Y (g t)) n)
    (outside : ∀ v w, f v = pullH ℚ (subVal (P.Y (g t))) n w → v = 0)
    (realize : ∀ r : Path t t, ∃ b, C.Orbit V.toArithmeticSystem C.W.zero b ∧
      ∀ v, f (b.val *ᵥ v) = pullH ℚ (P.route (r.map g.continuous)) n (f v)) :
    IrredAtHome C V.toArithmeticSystem := by
  let i : (ι → ℚ) →ₗ[ℚ] P.E ℚ (n+1) (g t) :=
    (δH ℚ (subVal (P.Y (g t))) (show n+1=n+1 from rfl)).comp f
  refine irred_of_sharp (captured_sharp P g t sharp cap) i ?_ ?_ h
  · intro v w he
    apply sub_eq_zero.mp
    have hz : i (v-w) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨b,hb⟩ := (exact_pullH_δH ℚ (subVal (P.Y (g t))) (show n+1=n+1 from rfl)
      (f (v-w))).mp hz
    exact outside _ b hb.symm
  · intro q
    unfold πpath at q
    induction q with
    | mk r =>
      obtain ⟨b,hb,eq⟩ := realize r
      refine ⟨b,hb,fun v => ?_⟩
      simp only [i,LinearMap.comp_apply,eq,← mk_map,P.tr_δ]

end AbsoluteHodge.Bridge.Disk
