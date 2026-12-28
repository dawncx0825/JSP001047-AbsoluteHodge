module
public import Bridge.TateReadFiber
public import Bridge.TateGalPair
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {S : SchFT W.A} (hs : Smooth S.π) (hp : IsProjective S.π)
    {i j : ℤ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (m : Marking W I (Cell.single S) i) (n : Marking W J (Cell.single S) j)
    {A : HodgeSystem 2 W I} {M : HodgeSystem 2 W J}
local notation "Z" => asQP S hs hp
local notation "P" => ℚ_[2]


def bettiBasis : Basis I ℚ (((Z).B (W.loc W.zero).toRingHom ℚ).slice i) :=
  (m.b W.zero).map (cellBetti S hs hp (W.loc W.zero).toRingHom ℚ i).symm

def castVector (l : I) : ((Z).B (W.loc W.zero).toRingHom P).slice i :=
  (Sing.bCoeff _ (algebraMap ℚ P).toAddMonoidHom).slice i (bettiBasis hs hp m l)

theorem read_action (h : m.DefinesRail A)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a)
    (l : I) :
    ((Z).galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom
      (a := (W.loc W.zero).toRingHom) (b := (W.loc W.zero).toRingHom) rfl
        (RingHom.ext k)).slice i (castVector hs hp m l) =
      ∑ a, (A.tr W.zero W.zero (W.via σ.toRingHom k)).val a l • castVector hs hp m a := by
  let := BettiMarkingLaws.holds
  let : ArtinKit := ArtinKit.assembled
  let r := (W.loc W.zero).toRingHom
  let Y := S.baseChange (Sp.map r)
  let c := S.cart (Sp.map r)
  have sy : Smooth Y.π := MorphismProperty.of_isPullback («P» := @Smooth) c.pb hs
  have py : IsProjective Y.π := MorphismProperty.of_isPullback («P» := @IsProjective) c.pb hp
  have here : (Sp.map r).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt r := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have there : (Sp.map r).pt (Sp.pt σ.toRingHom) = Sp.pt r := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (show σ.toRingHom.comp r = r from RingHom.ext k)
  have act := (BettiMarkingLaws.conj h.toDefinesArithmeticTransport
    (Cell.Along.isCart_singleCart c) W.zero W.zero σ.toRingHom k here there (fun _ => rfl)).eq l
  have read (t : ℂ →+* ℂ) (e : (Sp.map r).pt (Sp.pt t) = Sp.pt r) (a : I) :
      RingFiber.readFiber r c hs hp i r t e (castVector hs hp m a) =
        (Cell.Along.singleCart c).etLift 2 i e (m.b W.zero a) := by
    refine (RingFiber.at_cast r c hs hp i r t e (bettiBasis hs hp m a)).trans ?_
    erw [bettiBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
  apply (RingFiber.readFiber r c hs hp i r σ.toRingHom there).injective
  have e := RingFiber.at_loop r c hs hp sy py i r (RingHom.id ℂ) here σ.toRingHom
    (s' := r) rfl (RingHom.ext k) there (castVector hs hp m l)
  refine e.trans ?_
  rw [read,map_sum]
  simp only [map_smul,read]
  exact act

theorem read_total (h : m.DefinesRail A)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a)
    (l : I) :
    (Z).galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom
      (a := (W.loc W.zero).toRingHom) (b := (W.loc W.zero).toRingHom) rfl
        (RingHom.ext k) (castVector hs hp m l).val =
      ∑ a, (A.tr W.zero W.zero (W.via σ.toRingHom k)).val a l • (castVector hs hp m a).val := by
  have e := congrArg Subtype.val (read_action hs hp m h σ k l)
  refine e.trans ?_
  exact map_sum (((Z).B (W.loc W.zero).toRingHom P).slice i).subtype _ _

#print axioms read_total
end AbsoluteHodge.Bridge.RankTest.Tate
