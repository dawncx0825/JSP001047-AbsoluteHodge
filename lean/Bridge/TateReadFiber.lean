module
public import Bridge.TateRingFiber
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate.RingFiber
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Plate
open OAI.NumberTheory.Transcendence
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {R : Type} [CommRing R] (r : R →+* ℂ)
    {X : SchFT R} {Y : SchFT ℂ} (c : SFT.Cart (Sp.map r) Y X)
    (hs : Smooth X.π) (hp : IsProjective X.π)
    (hs' : Smooth Y.π) (hp' : IsProjective Y.π)
    (i : ℤ) (s : R →+* ℂ) (t : ℂ →+* ℂ)
    (h : (Sp.map r).pt (Sp.pt t) = Sp.pt s)
local instance : ArtinKit := ArtinKit.assembled
local notation "P" => ℚ_[2]
local notation "Z" => asQP X hs hp
local notation "D" => Cell.single Y
local notation "u" => Cell.Along.singleCart c
local notation "a" => asQPAlong r (SFT.Cart.hom c) (SFT.Cart.over c) hs hp hs' hp'

def readFiber (h : (Sp.map r).pt (Sp.pt t) = Sp.pt s) : ((Z).B s P).slice i ≃ₗ[P] (D).ET 2 i :=
  (cellBetti X hs hp s P i).trans
    (((Cell.Along.isCart_singleCart c).pullBEquiv P i h).trans ((D).jspBETIso (Sp.pt t) 2 i))

theorem at_cast (x : ((Z).B s ℚ).slice i) :
    readFiber r c hs hp i s t h
      ((Sing.bCoeff _ (algebraMap ℚ P).toAddMonoidHom).slice i x) =
    (u).etLift 2 i h (cellBetti X hs hp s ℚ i x) := by
  let y := cellBetti X hs hp s ℚ i x
  have b : (u).pullB P i h ((Cell.single X).castB (Sp.pt s) i ℚ P y) =
      (D).castB (Sp.pt t) i ℚ P ((u).pullB ℚ i h y) :=
    ((u).postS_pullB i h (algebraMap ℚ P).toAddMonoidHom y).symm
  have e := cellBetti_coeff X hs hp s ℚ i (algebraMap ℚ P).toAddMonoidHom x
  exact (congrArg ((D).jspBETIso (Sp.pt t) 2 i)
    ((congrArg ((u).pullB P i h) e).trans b)).trans
      ((D).jspBETIso_castB (Sp.pt t) 2 i _)

theorem at_comp (ht : (Sp.map r).pt (Sp.pt t) = Sp.pt (t.comp r))
    (x : ((Z).B (t.comp r) P).slice i) :
    readFiber r c hs hp i (t.comp r) t ht x = fiberMap (Z) r Y hs' hp' (a) t i 2 x :=
  congrArg ((D).jspBETIso (Sp.pt t) 2 i)
    (cellBetti_along r c.hom c.over hs hp hs' hp' t ht P i x).symm

include hs' hp' in
theorem at_loop {s' : R →+* ℂ} (t' : ℂ →+* ℂ)
    (e : t.comp r = s) (e' : t'.comp r = s')
    (h' : (Sp.map r).pt (Sp.pt t') = Sp.pt s') (x : ((Z).B s P).slice i) :
    readFiber r c hs hp i s' t' h' (((Z).galAt P r t t' e e').slice i x) =
      readFiber r c hs hp i s t h x := by
  subst s s'
  rw [at_comp r c hs hp hs' hp',at_comp r c hs hp hs' hp']
  exact fiberMap_gal (Z) r Y hs' hp' (a) t t' i 2 x

#print axioms at_cast
#print axioms at_loop
end AbsoluteHodge.Bridge.RankTest.Tate.RingFiber
