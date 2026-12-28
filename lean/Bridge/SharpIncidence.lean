module
public import Bridge.SharpEval
public import Bridge.SharpLift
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
variable {κ X : Type} [Fintype κ] [TopologicalSpace X]


structure Incidence (W : Hall) (M : AffineCompactification W.A)
    (d : Option κ → (ambient M).X.Raw) (G : VanPacket X (Arc.Space κ)) where
  proj : C(X,(ambient M).pt (W.seat W.a))
  embed : ∀ b : G.good, IsEmbedding (proj.comp (subVal (G.Y b)))
  image : ∀ (b : G.good) y, y ∈ range (proj.comp (subVal (G.Y b))) ↔
    sectionValue (W := W) (ambient M) d b.val y.val = 0
  surj : Function.Surjective (pullH ℚ proj (M.d : ℤ))

variable {G : VanPacket X (Arc.Space κ)} {d : Option κ → (ambient M).X.Raw}
    (A : Incidence W M d G) {S : Set ℂ} (ok : S ⊆ unobstructed Q.C)
    (g : C(S,G.good))

def hostPoint (t : S) : Q.host.pt (Q.C.W.seat (strand ok t)) ≃ₜ (ambient M).pt (W.seat W.a) :=
  Q.cart.anHomeomorph (Q.base_read _ (fixed_base ok t))

def liftHost : Disk.Projection G g (strand ok) Q.host :=
  cartesian Q.cart ⟨fun x => (A.proj x).val,continuous_subtype_val.comp A.proj.continuous⟩ (fun s x _ =>
    (A.proj x).property.trans (Q.base_read _ (fixed_base ok s)).symm)

theorem liftHost_read (q : G.probe g) :
    Q.toAmbient.pt ((liftHost Q A ok g).src q) = (A.proj q.val.1).val :=
  Q.cart.ptLift_fst _ _ ((A.proj q.val.1).property.trans
    (Q.base_read _ (fixed_base ok q.val.2)).symm)

def compareHost (t : S) : C(Q.host.pt (Q.C.W.seat (strand ok t)),(ambient M).pt (W.seat W.a)) :=
  ⟨hostPoint Q ok t,(hostPoint Q ok t).continuous⟩

theorem host_square (t : S) :
    (compareHost Q ok t).comp ((liftHost Q A ok g).atPoint t) =
      A.proj.comp (subVal (G.Y (g t))) :=
  ContinuousMap.ext fun x => Subtype.ext (liftHost_read Q A ok g (G.atFiber g t rfl x))

#print axioms host_square
end AbsoluteHodge.Bridge.Affine.Pencil
