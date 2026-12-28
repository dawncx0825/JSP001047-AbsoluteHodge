module
public import Bridge.OrbitRealShoreArc

/-! A total class over an arbitrary affine test scheme is transported whenever every finite étale section has the prescribed endpoints. The test scheme need not be finite over the base. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale EtSite Cell Site OverPoint

variable {R D : Type} [CommRing R] [CommRing D] {f : R →+* D}
    {x y : (Sp R).GeomPt} {s : x.Lift (Sp.map f)} {t : y.Lift (Sp.map f)}

theorem up_read (s : x.Lift (Sp.map f)) : s.up.rv.comp f = x.rv := by
  apply Function.LeftInverse.injective Sp.pre_map
  rw [Sp.map_comp,map_rv,map_rv]
  exact s.fac

def readSol {B : Type} [CommRing B] [Algebra R B]
    (s : x.Lift (Sp.map f)) (u : Sol f B) : Sol x.rv B :=
  (u.map s.up.rv).ofEq (up_read s)

variable [ConnectedSpace (PrimeSpectrum R)]

def ReadsAll (s : x.Lift (Sp.map f)) (t : y.Lift (Sp.map f)) (g : EtPath x y) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (u : Sol f B), g.trSol (readSol s u) = readSol t u

theorem ReadsAll.transport {g : EtPath x y} (r : ReadsAll s t g)
    {A : Cell (SchFT R)} {B : Cell (SchFT D)} (h : LisseCohomology A)
    {a : B.Along A (Sp.map f)} (ha : a.IsCart)
    (N : ℕ) [NeZero N] (i : ℤ) (l : A.Leg x) (m : A.Leg y)
    (j : Along l.cell B s.hom) (hj : j.base ≫ a.base = l.arrow.base)
    (k : Along m.cell B t.hom) (hk : k.base ≫ a.base = m.arrow.base)
    (b : B.Het (ZMod N) i) :
    h.transportHet N i l m g (j.pullHet (ZMod N) i b) = k.pullHet (ZMod N) i b := by
  apply (m.stalk (ZMod N) i).injective
  rw [← h.transport_stalk,l.stalk_pull (ZMod N) i ha s j hj,m.stalk_pull (ZMod N) i ha t k hk]
  obtain ⟨Q,_,_,_,_,e,he⟩ := (h.lisse N i).represent
  obtain ⟨u,hu⟩ := of_global (((spMap f).pull_map he).global (h.global_bc N i ha b))
  have eq {z : (Sp R).GeomPt} (v : z.Lift (Sp.map f)) :
      e z (ha.germHet (ZMod N) i v b) = readSol v u := by
    induction z,v using OverPoint.Lift.induction with | taut w => exact (hu w).symm
  exact (e y).injective ((g.tr_map (h.lisse N i) lisse_sol he _).symm.trans
    ((congrArg g.trSol (eq s)).trans ((r u).trans (eq t).symm)))

end AbsoluteHodge.Bridge.Disk.Shore
