module
public import Bridge.OrbitRealPowerTop
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! Keep the exact auxiliary section of every ramified platform. -/
@[expose] public noncomputable section
set_option maxHeartbeats 880000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti PeriodBounds.MarkedSystems Curves

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)

variable [Analytic.Connectivity] [AnalyticMoves] [AnRegular]

theorem ramified_aux (odd : Odd F.d) :
    ∃ c : Bubble σ, Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe D.good ∧ c.val 1 = 0 ∧
      ∀ r : ℕ, r ≠ 0 → ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
        ∀ H : Hall, L ≤ H.E → ∃ P : D.Platform H,
          P.C.aux = 1 ∧ Admits (Arc.wind c r) (Cuts.stage P.C) P.χ := by
  obtain ⟨x,fin⟩ := D.finite_at_zero
  obtain ⟨n,γ,sharp⟩ := sharp_loops D.family.sharpPencil odd x
  obtain ⟨c,⟨j⟩,c1,v1,cp⟩ := Arc.winding_exists (U := D.good) D.family.open_good D.zero_mem γ
  refine ⟨c,⟨j⟩,c1,v1,fun r hr => ?_⟩
  let b := Arc.wind c r
  obtain ⟨hz,hm,o,v⟩ := Arc.wind_good c j c1 v1 hr
  obtain ⟨R,matchR⟩ := D.matched_route b
  have cap := cp r hr
  have bad (z : ℂ) (h : aeval z b.Q = 0) : aeval z R.p = 0 :=
    not_ne_iff.mp (fun ne => ((R.points z).mpr ne).1 h)
  obtain ⟨L,hL,supply⟩ := punctures ((R.points 1).mp o) (bad 0 hz) (bad (-1) hm)
  refine ⟨L,hL,fun H le => ?_⟩
  obtain ⟨C,h⟩ := supply H le
  obtain ⟨K,M,sq,read⟩ := D.model (u := R.travel h) (fun z => R.safe (R.leg h z))
  have := R.connected o
  refine ⟨{ C := C
            cusp := h.cusp
            large := h.large
            U := b.safe D.good
            t := ⟨1,o⟩
            g := b.map D.good
            l := R.along h
            K := K
            M := M
            b := fun s => Subtype.ext ((read _).trans (R.along_eq h s))
            e := R.start h o
            vert := ?_
            x := x
            n := n
            γ := γ
            sharp := sharp
            cap := cap
            χ := R.travel h
            frame := sq
            zero := R.back h o v },h.aux,?_⟩
  · intro s
    exact (C.ptBase H.a s.val (R.leaves h s)).trans
      (C.ptBase H.a 1 (R.leaves h ⟨1,o⟩)).symm
  · have a : Trial.Match b R.l R.u := ⟨matchR.unit,matchR.s,matchR.t⟩
    have m := a.comp (R.leg h)
    rw [R.leg_eq] at m
    exact ⟨m.unit,m.s,m.t⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered

namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

def fieldBase (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] : Hall where
  E := L
  A := L
  geometric F _ _ :=
    (Algebra.TensorProduct.lid L F).toMulEquiv.isDomain_iff.mpr inferInstance
  a := ⟨algebraMap L ℂ,fun _ => rfl⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
