module
public import Bridge.RelativeFinal
public import Bridge.QuotientSharp
public import Bridge.OrbitRealBaseChange
public import Bridge.OrbitRealFidelity
public import Bridge.OrbitRealThread

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
variable {H : Hall} {C : Cage H} {S : Set ℂ} (ok : S ⊆ unobstructed C)

def strand : C(S,C.W.Pt) :=
  ⟨fun z => C.pt H.a z.val (ok z.property), C.continuous_pt continuous_const continuous_subtype_val⟩

theorem fixed_base (z : S) : C.baseHom.pt (strand ok z) = H.a :=
  C.ptBase H.a z.val (ok z.property)

theorem strand_at_one (aux : C.aux = 1) (one : 1 ∈ S) :
    C.W.loc C.W.zero = strand ok ⟨1,one⟩ := by
  rw [C.W.loc_zero]
  apply C.pt_ext
  · rw [fixed_base]
    exact C.baseHom_anchored
  · change H.a (C.retraction C.w) = C.pt H.a 1 (ok one) C.w
    exact (show H.a (C.retraction C.w) = 1 by rw [C.retraction_w,aux,map_one]).trans
      (C.ptW H.a 1 (ok one)).symm

variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)

abbrev Ramified.clockMap := Q.k.ψ.comp (travel P.F P.C)
abbrev Ramified.baseMap := Q.clockMap.comp (Polynomial.C : W.A →+* Polynomial W.A)

open Polynomial in
theorem Ramified.clock_read (x : Q.C.W.Pt) (b : Q.C.baseHom.pt x = Q.H.a) :
    x.toRingHom.comp Q.clockMap = eval₂RingHom W.a.toRingHom ((x Q.C.w)^Q.r) := by
  have base (t : P.H.A) : Q.k.ψ (P.C.baseHom.ψ t) = Q.C.baseHom.ψ (Q.F.ψ t) :=
    congrArg (fun g => g.ψ t) Q.branch.base
  apply Polynomial.ringHom_ext
  · intro t
    simp only [clockMap,travel,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C,base]
    exact (congrArg (fun y : Q.H.Pt => y (Q.F.ψ (P.F.ψ t))) b).trans
      (congrArg (fun y : W.Pt => y t) (P.pt.comp Q.pt).anchored)
  · have pow : Q.k.ψ P.C.w = (show Q.C.W.A from Q.C.w) ^ Q.r := Q.branch.power
    simp only [clockMap,travel,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_X,coe_eval₂RingHom,eval₂_X]
    rw [pow,map_pow]
    rfl

theorem Ramified.base_read (x : Q.C.W.Pt) (b : Q.C.baseHom.pt x = Q.H.a) :
    (Sp.map Q.baseMap).pt (Q.C.W.seat x) = W.seat W.a := by
  rw [Sp.map_pt]
  change Sp.pt ((Sp.pt x.toRingHom).toRingHom.comp Q.baseMap) = Sp.pt W.a.toRingHom
  rw [Sp.toRingHom_pt,baseMap,← RingHom.comp_assoc,Q.clock_read x b]
  exact congrArg Sp.pt (RingHom.ext fun t => Polynomial.eval₂_C _ _)

#print axioms strand_at_one
#print axioms Ramified.clock_read
#print axioms Ramified.base_read
end AbsoluteHodge.Bridge.Affine.Pencil
