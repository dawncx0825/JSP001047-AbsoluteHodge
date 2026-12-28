module
public import Bridge.FiberGal
public import Bridge.EtaleBaseChange
public import Bridge.EtaleLift

/-! The geometric étale lift agrees with changing embeddings in Plate,
including when the original field is not algebraically closed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate OAI.NumberTheory.Transcendence
variable {K L : Type} [Field K] [Field L] [IsAlgClosed L] (r : K →+* L)
    {X : SchFT K} {Y : SchFT L} (g : Y.X ⟶ X.X)
    (hg : g ≫ X.π = Y.π ≫ Sp.map r)
    (hs : Smooth X.π) (hp : IsProjective X.π)
    (hs' : Smooth Y.π) (hp' : IsProjective Y.π)
    (s : K →+* ℂ) (t t' : L →+* ℂ) (i : ℤ) (p : ℕ) [Fact p.Prime]
local notation "Z" => asQP X hs hp
local notation "f" => asQPAlong r g hg hs hp hs' hp'
local notation "u" => Cell.Along.single (Sp.map r) g hg
local notation "P" => ℚ_[p]

theorem fiberMap_transport (e : t.comp r = s)
    (ht : (Sp.map r).pt (Sp.pt t) = Sp.pt s)
    (x : ((Z).B s ℚ).slice i) :
    fiberMap (Z) r Y hs' hp' (f) t' i p
      (((Z).galAt P r t t' e rfl).slice i
        (Sing.inflateN ((Z).pt s) P i (ExtQ.emb P x))) =
      (u).etLift p i ht (cellBetti X hs hp s ℚ i x) := by
  subst s
  let : ArtinKit := ArtinKit.assembled
  let z := Sing.inflateN ((Z).pt (t.comp r)) P i (ExtQ.emb P x)
  refine (fiberMap_gal (Z) r Y hs' hp' (f) t t' i p z).trans ?_
  let h := cellBetti_along r g hg hs hp hs' hp' t ht P i z
  let y := cellBetti X hs hp (t.comp r) ℚ i x
  have a := cellBetti_extend X hs hp (t.comp r) i P x
  have b : (u).pullB P i ht ((Cell.single X).castB (Sp.pt (t.comp r)) i ℚ P y) =
      (Cell.single Y).castB (Sp.pt t) i ℚ P ((u).pullB ℚ i ht y) :=
    ((u).postS_pullB i ht (algebraMap ℚ P).toAddMonoidHom y).symm
  exact (congrArg ((Cell.single Y).jspBETIso (Sp.pt t) p i)
    (h.trans ((congrArg ((u).pullB P i ht) a).trans b))).trans
      ((Cell.single Y).jspBETIso_castB (Sp.pt t) p i _)

end AbsoluteHodge.Bridge
