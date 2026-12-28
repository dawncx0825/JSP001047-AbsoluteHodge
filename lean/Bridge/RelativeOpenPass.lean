module
public import Bridge.RelativeBertini
public import Bridge.GenericPass

/-! A nonempty open of a Hall with injective evaluation contains
the image of a further pointed passage with injective evaluation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems
variable {W : Hall}

theorem open_pass (inj : Function.Injective W.a) {U : (Sp W.A).Opens}
    (hu : (U : Set (Sp W.A)).Nonempty) :
    ∃ (H : Hall) (F : Pass H W), F.Pointed ∧ Function.Injective H.a ∧
      ∀ s, Sp.map F.ψ s ∈ U := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨_,⟨a,rfl⟩,ha,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (U.isOpen.mem_nhds hx)
  have ne : a ≠ 0 := fun e => (PrimeSpectrum.mem_basicOpen a x).mp ha (e.symm ▸ Ideal.zero_mem _)
  have nz : W.a a ≠ 0 := (map_ne_zero_iff W.a inj).mpr ne
  obtain ⟨H,F,pt,faith,c⟩ := Disk.generic_pass W (fun _ : Unit => (W.a a)⁻¹)
  obtain ⟨b,hb⟩ := c ()
  have eq : H.a (F.ψ a) = W.a a := congrArg (fun z : W.Pt => z a) pt.anchored
  have inv : IsUnit (F.ψ a) := IsUnit.of_mul_eq_one b (faith (by
    rw [map_mul,map_one,eq,hb,mul_inv_cancel₀ nz]))
  refine ⟨H,F,pt,faith,fun s => sub ((PrimeSpectrum.mem_basicOpen a _).mpr ?_)⟩
  change F.ψ a ∉ (s : PrimeSpectrum H.A).asIdeal
  exact fun h => s.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h inv)

#print axioms open_pass
end AbsoluteHodge.Bridge.Affine.Pencil
