module
public import Bridge.RelativeTravel
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 290000

open PeriodBounds.MarkedSystems Polynomial SFT
variable {R : Type} [CommRing R] {Y : SchFT R} {ι : Type}
    (I : (family Y).X.IdealSheafData) (D : ι → Y.X.IdealSheafData)

abbrev total := (family Y).closedSub I
abbrev incl := ((family Y).closedImm I).hom
abbrev walls := fun k : ι => ((D k).comap (projY Y)).comap (incl I)
abbrev combined (k : Option ι) := Option.elim k I (fun t => (D t).comap (projY Y))

theorem projective_total [IsProjective Y.π] : IsProjective (total I).π := by
  have : IsProjective (family Y).π :=
    IsProjective.of_isPullback (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  rw [← ((family Y).closedImm I).over]
  have := IsProjective.of_isClosedImmersion ((family Y).closedImm I).hom
  exact IsProjective.comp _ _

theorem cut_stratum [Smooth Y.π] {d : ℕ} (dim : ∀ y, Y.π.rdim y = d+1)
    (z : (total I).X) (h : (family Y).π.SNCAt (incl I z) (combined I D)) :
    (total I).π.SNCAt z (walls I D) ∧ (total I).π.rdim z = d := by
  have hk : (incl I).ker = ⨆ _j : Unit, combined I D none := by
    rw [iSup_const]
    exact (family Y).ker_closedImm I
  have inj : Function.Injective (fun _ : Unit => (none : Option ι)) :=
    Function.injective_of_subsingleton _
  rw [← ((family Y).closedImm I).over]
  constructor
  · have h1 := h.stratum_range inj (Option.some_injective _) (by simp) hk
    exact h1
  · have hd := h.rdim_stratum_range inj hk
    rw [rdim_baseChange (Y.cart (Sp.map Polynomial.C)).pb,dim] at hd
    simpa using hd.symm

#print axioms projective_total
#print axioms cut_stratum
end AbsoluteHodge.Bridge.Affine.Pencil
