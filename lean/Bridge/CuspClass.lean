module
public import Bridge.CuspMovingSeed

/-! A class defined over an auxiliary affine chart, read at two
Puiseux-related lifts, suffices for the finite transport identity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open IteratedPeriods.Etale EtSite Cell Site OverPoint
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R] {x : R →+* ℂ} {A : Cell (SchFT R)} {i : ℤ}
    {l : A.Leg (Arch.toGeomPt (Sp.pt x))} {N : ℕ} [NeZero N]
    {S : Setting R} {σ : ℂ →+* ℂ}

/-- The chart, its two lifts and the global class may all depend on
the modulus and on the vector being transported. -/
def CommonClass (S : Setting R) (σ : ℂ →+* ℂ)
    (l : A.Leg (Arch.toGeomPt (Sp.pt x))) (N : ℕ) [NeZero N] (i : ℤ)
    (u v : l.cell.Het (ZMod N) i) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D)
    (s t : (Arch.toGeomPt (Sp.pt x)).Lift (Sp.map (algebraMap R D)))
    (B : Cell (SchFT D)) (a : B.Along A (Sp.map (algebraMap R D)))
    (j : Along l.cell B s.hom) (k : Along l.cell B t.hom)
    (z : B.Het (ZMod N) i),
    Follows S S σ s.up.rv t.up.rv ∧ a.IsCart ∧
    j.base ≫ a.base = l.arrow.base ∧ k.base ≫ a.base = l.arrow.base ∧
    j.pullHet (ZMod N) i z = u ∧ k.pullHet (ZMod N) i z = v

theorem CommonClass.transport [ConnectedSpace (PrimeSpectrum R)]
    {u v : l.cell.Het (ZMod N) i} (pair : CommonClass S σ l N i u v)
    (h : LisseCohomology A) {g : Route x x} (lift : Transports S S σ g) :
    h.transportHet N i l l g u = v := by
  obtain ⟨D,_,_,s,t,B,a,j,k,z,rel,hc,hj,hk,rfl,rfl⟩ := pair
  exact ReadsAll.transport (s:=s) (t:=t) (readsAll_of_follows lift rel) h hc N i l l j hj k hk z

#print axioms CommonClass.transport
end AbsoluteHodge.Bridge.Disk.Shore
