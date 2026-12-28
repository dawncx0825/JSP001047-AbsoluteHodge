module
public import Bridge.SharpHost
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

open Polynomial
theorem Ramified.evaluated {κ : Type} [Fintype κ]
    (d : Option κ → (ambient M).X.Raw) (p : Option κ → W.A[X])
    (st : ∀ y, P.I.stalk y = Ideal.span {varying (ambient M) d p y})
    (x : Q.C.W.Pt) (hx : Q.C.baseHom.pt x = Q.H.a)
    (z : Q.host.X.pt ℂ) (hz : Q.host.π.pt z = Q.C.W.seat x) :
    z.support ∈ range Q.arrow.hom ↔
      ∑ i, eval₂ W.a.toRingHom ((x Q.C.w)^Q.r) (p i) *
        (Q.toAmbient.pt z).eval (d i) = 0 := by
  have eq : (family (ambient M)).π.pt (Q.toFamily.hom.pt z) =
      Sp.pt (eval₂RingHom W.a.toRingHom ((x Q.C.w)^Q.r)) := by
    rw [Q.toFamily.pb.pt_comm,hz]
    rw [← Q.clock_read x hx]
    change (Sp.map Q.k.ψ ≫ Sp.map (travel P.F P.C)).pt (Sp.pt x.toRingHom) = _
    rw [← Sp.map_comp,Sp.map_pt,Sp.toRingHom_pt]
  rw [Q.incidence z st]
  simp only [varying,map_sum,map_mul,eval_spCoord,eq,Sp.toRingHom_pt,toAmbient,pt_comp,
    Scheme.pt.eval_pt,coe_eval₂RingHom]

def sectionValue {κ : Type} [Fintype κ] (Y : SchFT W.A)
    (d : Option κ → Y.X.Raw) (v : Arc.Space κ) (z : Y.X.pt ℂ) :=
  ∑ i, Arc.component v i * z.eval (d i)

theorem Ramified.test {κ : Type} [Fintype κ]
    (d : Option κ → (ambient M).X.Raw) (p : Option κ → W.A[X])
    (st : ∀ y, P.I.stalk y = Ideal.span {varying (ambient M) d p y})
    {S : Set ℂ} (ok : S ⊆ unobstructed Q.C) (t : S) (v : Arc.Space κ)
    {c : ℂ} (ne : c ≠ 0)
    (val : ∀ i, eval₂ W.a.toRingHom (t.val^Q.r) (p i) = c * Arc.component v i)
    (z : Q.host.X.pt ℂ) (hz : Q.host.π.pt z = Q.C.W.seat (strand ok t)) :
    z.support ∈ range Q.arrow.hom ↔ sectionValue (W := W) (ambient M) d v (Q.toAmbient.pt z) = 0 := by
  have e : (strand ok t) Q.C.w = t.val := Q.C.ptW _ _ (ok t.property)
  rw [Q.evaluated d p st _ (fixed_base ok t) z hz,e]
  simp only [val,mul_assoc,← Finset.mul_sum,mul_eq_zero,ne,false_or,sectionValue]

#print axioms Ramified.evaluated
#print axioms Ramified.test
end AbsoluteHodge.Bridge.Affine.Pencil
