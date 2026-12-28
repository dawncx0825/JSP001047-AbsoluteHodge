module
public import Bridge.RelativeStratum
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial SFT
variable {W H : Hall} {Y : SchFT W.A} {ι : Type} [Finite ι]
    (I : (family Y).X.IdealSheafData) (D : ι → Y.X.IdealSheafData)
    (F : Pass H W) (C : Cage H)

abbrev moving := (total I).baseChange (Sp.map (travel F C))
abbrev forgetTime := ((total I).cart (Sp.map (travel F C))).hom
abbrev cuts := fun k : ι => (walls I D k).comap (forgetTime I F C)

theorem moving_properties [Smooth Y.π] [IsProjective Y.π] {d : ℕ} (dim : ∀ y, Y.π.rdim y = d+1)
    (p : W.A[X]) (clear : IsUnit (travel F C p))
    (ok : ∀ x, IsUnit (Sp.raw p ((family Y).π x)) → (family Y).π.SNCAt x (combined I D)) :
    IsProjective (moving I F C).π ∧ (moving I F C).π.SNC (cuts I D F C) ∧
    ∀ z, (moving I F C).π.rdim z = d := by
  have sq := ((total I).cart (Sp.map (travel F C))).pb
  have on_cut (z : (moving I F C).X) :
      (total I).π.SNCAt (forgetTime I F C z) (walls I D) ∧
      (total I).π.rdim (forgetTime I F C z) = d := by
    apply cut_stratum I D dim
    apply ok
    have eq : incl I ≫ (family Y).π = (total I).π := ((family Y).closedImm I).over
    have e : forgetTime I F C ≫ (total I).π =
        (moving I F C).π ≫ Sp.map (travel F C) := sq.w
    rw [← Scheme.Hom.comp_apply,eq,← Scheme.Hom.comp_apply,e,Scheme.Hom.comp_apply,
      Sp.raw_unit_iff]
    let s : PrimeSpectrum C.W.A := (moving I F C).π z
    change travel F C p ∉ s.asIdeal
    exact fun h => s.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h clear)
  exact ⟨IsProjective.of_isPullback sq (projective_total I),
    snc_iff.mpr fun z => SNCAt.baseChange sq (on_cut z).1,
    fun z => ((on_cut z).1.smoothAt.rdim_baseChange sq).trans (on_cut z).2⟩

#print axioms moving_properties
end AbsoluteHodge.Bridge.Affine.Pencil
