module
public import Bridge.DyadicClock
public import Bridge.DyadicTensor
public import Bridge.DyadicWalk
public import Bridge.RelativePrimitive

/-! Every torsion étale class of the actual central pencil fiber spreads.
On a sufficiently small punctured disk the two branches through conjugate
central points act on its restrictions by the prescribed transport. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 3000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology Analytic Puiseux Disk.Shore LaurentSeries
open scoped TensorProduct
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)

namespace Ramified
open Polynomial
attribute [local instance] clockAlg
local notation "Z" => single (total P.I)

abbrev actual : Along (single Q.main) (single (total P.I)) (Sp.map Q.clockMap) :=
  (Along.singleCart (P.fibers.cart (Sp.map Q.k.ψ))).comp'
    (Along.singleCart ((total P.I).cart (Sp.map (travel P.F P.C))))
    _ (Sp.map_comp ..).symm

abbrev closedFiber := (single (total P.I)).bch (Sp.map (Q.axis 0))

def centralAction (σ : ℂ →+* ℂ) (k : ∀ t, σ (Q.H.loc Q.H.zero t) = Q.H.loc Q.H.zero t) :
    Along Q.closedFiber Q.closedFiber (Sp.map σ) :=
  ((Z).isCart_bc _).lift ((Z).bc (Sp.map (Q.axis 0))) _
    ((Sp.map_comp ..).symm.trans (congrArg Sp.map (Q.center_fixed σ k)))

variable {N : ℕ} [NeZero N] {i : ℤ}

def centerValue {L : Type} [CommRing L] [Algebra W.A[X] L]
    (f : ℂ → L →+* ℂ) (e : (f 0).comp (algebraMap W.A[X] L) = Q.axis 0)
    (b : ((Z).bch (Sp.map (algebraMap W.A[X] L))).Het (ZMod N) i) :
    Q.closedFiber.Het (ZMod N) i :=
  (((Z).isCart_bc _).lift ((Z).bc (Sp.map (Q.axis 0))) (Sp.map (f 0))
    ((Sp.map_comp ..).symm.trans (congrArg Sp.map e))).pullHet (ZMod N) i b

omit [NeZero N] in
theorem center_compare {L : Type} [CommRing L] [Algebra W.A[X] L]
    (σ : ℂ →+* ℂ) (k : ∀ t, σ (Q.H.loc Q.H.zero t) = Q.H.loc Q.H.zero t)
    (f g : ℂ → L →+* ℂ) (eq : σ.comp (f 0) = g 0)
    (e : (f 0).comp (algebraMap W.A[X] L) = Q.axis 0)
    (e' : (g 0).comp (algebraMap W.A[X] L) = Q.axis 0)
    (b : ((Z).bch (Sp.map (algebraMap W.A[X] L))).Het (ZMod N) i) :
    (Q.centralAction σ k).pullHet (ZMod N) i (Q.centerValue f e b) = Q.centerValue g e' b := by
  unfold centerValue
  have he : Sp.map σ ≫ Sp.map (f 0) = Sp.map (g 0) :=
    (Sp.map_comp ..).symm.trans (congrArg Sp.map eq)
  rw [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ he]
  apply congrArg (fun s : Along _ _ _ => s.pullHet (ZMod N) i b)
  apply ((Z).isCart_bc _).hom_ext
  unfold centralAction
  rw [Along.comp'_base, Category.assoc, Along.IsCart.lift_base, Along.IsCart.lift_base,
    Along.IsCart.lift_base]

theorem transport_near (σ : ℂ ≃+* ℂ) (k : ∀ t, σ (Q.H.loc Q.H.zero t) = Q.H.loc Q.H.zero t)
    (v : Q.closedFiber.Het (ZMod N) i) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra W.A[X] L) (_ : Algebra.Etale W.A[X] L)
      (b : ((Z).bch (Sp.map (algebraMap W.A[X] L))).Het (ZMod N) i)
      (f g : ℂ → L →+* ℂ)
      (e : (f 0).comp (algebraMap W.A[X] L) = Q.axis 0)
      (e' : (g 0).comp (algebraMap W.A[X] L) = Q.axis 0),
      HolAt (fun t => Sp.pt (f t)) 0 ∧ HolAt (fun t => Sp.pt (g t)) 0 ∧
      (∀ᶠ t in 𝓝 0, (f t).comp (algebraMap W.A[X] L) = Q.axis t ∧
        (g t).comp (algebraMap W.A[X] L) = Q.axis t) ∧
      Q.centerValue f e b = v ∧
      Q.centerValue g e' b = (Q.centralAction σ.toRingHom k).pullHet (ZMod N) i v ∧
      ∀ᶠ z in comap Complex.im atTop, Q.C.Good Q.H.zero z ∧
        ∃ s t : Q.sectionAt L z, s.toRingHom = f (q z) ∧ t.toRingHom = g (q z) ∧
          ∀ (l : (single Q.main).Leg (Arch.toGeomPt (Sp.pt (Q.point z)))),
          (∀ (r : Puiseux.Route (Q.point z) (Q.point z)),
            Transports (Q.C.setting Q.H.zero z) (Q.C.setting Q.H.zero z) σ.toRingHom r →
            Q.rail.toDefinesArithmeticTransport.ready.transportHet N i l l r
              (Paired.restrictClass Q.actual l s b) = Paired.restrictClass Q.actual l t b) ∧
          ∀ (w : ℂ), Q.C.Good Q.H.zero w →
          ∀ (l' : (single Q.main).Leg (Arch.toGeomPt (Sp.pt (Q.point w))))
            (r : Puiseux.Route (Q.point w) (Q.point w)),
            Transports (Q.C.setting Q.H.zero w) (Q.C.setting Q.H.zero w) σ.toRingHom r →
            let move := Q.rail.toDefinesArithmeticTransport.ready.transportHet N i l l'
              (walk (Q.T.atZ Q.H.zero z) (Q.T.atZ Q.H.zero w))
            Q.rail.toDefinesArithmeticTransport.ready.transportHet N i l' l' r
              (move (Paired.restrictClass Q.actual l s b)) = move (Paired.restrictClass Q.actual l t b) := by
  have hp : ∀ c, IsProper (((Z).X c).π) := by
    have := projective M
    have := projective_total P.I
    exact fun _ => IsProjective.isProper (total P.I).π
  obtain ⟨L,_,_,_,y,hy,b,hb⟩ := Paired.spread ((Z).isCart_bc (Sp.map (Q.axis 0))) hp v
  obtain ⟨f,g,hf,hg,ef,eg,ev,near⟩ := Q.chart y hy σ.toRingHom k
  obtain ⟨e,e'⟩ := ev.self_of_nhds
  have fval : Q.centerValue f e b = v := by
    unfold centerValue
    subst y
    exact hb
  refine ⟨L,inferInstance,inferInstance,inferInstance,b,f,g,e,e',hf,hg,ev,fval,?_,?_⟩
  · rw [← fval,Q.center_compare σ.toRingHom k f g (by rw [ef,eg]) e e' b]
  filter_upwards [near] with z hz
  obtain ⟨ok,s,t,es,et,eq⟩ := hz
  refine ⟨ok,s,t,es,et,fun l => ?_⟩
  let H := Q.rail.toDefinesArithmeticTransport.ready
  have step (r : Puiseux.Route (Q.point z) (Q.point z))
      (hr : Transports (Q.C.setting Q.H.zero z) (Q.C.setting Q.H.zero z) σ.toRingHom r) :=
    (Paired.common Q.actual l eq b).transport H hr
  exact ⟨step,fun w hw l' => Paired.return_to Q.T H ok hw (σ := σ.toRingHom) k l l' step⟩

#print axioms transport_near
end Ramified
end AbsoluteHodge.Bridge.Affine.Pencil
