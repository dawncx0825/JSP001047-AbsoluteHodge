module
public import Bridge.SharpStrand
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)

abbrev Ramified.toLine := ((family (ambient M)).baseChange (Sp.map (travel P.F P.C))).cart
  (Sp.map Q.k.ψ)
abbrev Ramified.toFamily := Q.toLine.comp ((family (ambient M)).cart (Sp.map (travel P.F P.C)))
abbrev Ramified.toAmbient := Q.toFamily.hom ≫ projY (ambient M)

theorem Ramified.cart :
    IsPullback Q.toAmbient Q.host.π (ambient M).π (Sp.map Q.baseMap) := by
  unfold baseMap clockMap
  rw [Sp.map_comp,Sp.map_comp]
  exact Q.toFamily.pb.paste_horiz ((ambient M).cart (Sp.map Polynomial.C)).pb

theorem Ramified.closed : IsClosedImmersion Q.arrow.hom := by
  have first := (SFT.comm_baseChange ((family (ambient M)).closedImm P.I)
    (Sp.map (travel P.F P.C))).pb
  have last := (SFT.comm_baseChange (SFT.Hom.baseChange ((family (ambient M)).closedImm P.I)
    (Sp.map (travel P.F P.C))) (Sp.map Q.k.ψ)).pb
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (last.paste_horiz first) inferInstance

theorem Ramified.ideal : Q.arrow.hom.ker = P.I.comap Q.toFamily.hom := by
  have first := (SFT.comm_baseChange ((family (ambient M)).closedImm P.I)
    (Sp.map (travel P.F P.C))).pb
  have last := (SFT.comm_baseChange (SFT.Hom.baseChange ((family (ambient M)).closedImm P.I)
    (Sp.map (travel P.F P.C))) (Sp.map Q.k.ψ)).pb
  have eq := Spread.Tower.ker_comap (last.paste_horiz first)
  rw [(family (ambient M)).ker_closedImm] at eq
  exact eq.symm

theorem Ramified.incidence (z : Q.host.X.pt ℂ) {v : (family (ambient M)).X.Raw}
    (st : ∀ x, P.I.stalk x = Ideal.span {v x}) :
    z.support ∈ range Q.arrow.hom ↔ (Q.toFamily.hom.pt z).eval v = 0 := by
  have := Q.closed
  have eq := Q.arrow.hom.support_ker
  rw [Q.arrow.hom.isClosedMap.isClosed_range.closure_eq,Q.ideal] at eq
  rw [← eq]
  change z.support ∈ (P.I.comap Q.toFamily.hom).support ↔ _
  rw [mem_support_iff_stalk_ne_top,stalk_section _ st,Ne,Ideal.span_singleton_eq_top,
    isUnit_rawMap,← Scheme.pt.support_pt,← eval_ne_zero_iff,not_ne_iff]

#print axioms Ramified.closed
#print axioms Ramified.ideal
#print axioms Ramified.incidence
end AbsoluteHodge.Bridge.Affine.Pencil
