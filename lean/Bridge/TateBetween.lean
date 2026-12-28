module
public import Bridge.TateReadFiber
public import Bridge.TateArithmetic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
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


def basisAt (s : W.Mark) : Basis I ℚ (((Z).B (W.loc s).toRingHom ℚ).slice i) :=
  (m.b s).map (cellBetti S hs hp (W.loc s).toRingHom ℚ i).symm

def vectorAt (s : W.Mark) (l : I) : ((Z).B (W.loc s).toRingHom P).slice i :=
  (Sing.bCoeff _ (algebraMap ℚ P).toAddMonoidHom).slice i (basisAt hs hp m s l)

theorem action_between (s : W.Mark) (h : m.DefinesRail A)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc s a)
    (l : I) :
    ((Z).galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom
      (a := (W.loc W.zero).toRingHom) (b := (W.loc s).toRingHom) rfl
        (RingHom.ext k)).slice i (castVector hs hp m l) =
      ∑ a, (A.tr W.zero s (W.via σ.toRingHom k)).val a l • vectorAt hs hp m s a := by
  let := BettiMarkingLaws.holds
  let : ArtinKit := ArtinKit.assembled
  let r := (W.loc W.zero).toRingHom
  let Y := S.baseChange (Sp.map r)
  let c := S.cart (Sp.map r)
  have sy : Smooth Y.π := MorphismProperty.of_isPullback («P» := @Smooth) c.pb hs
  have py : IsProjective Y.π := MorphismProperty.of_isPullback («P» := @IsProjective) c.pb hp
  have here : (Sp.map r).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt r := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  let b := (W.loc s).toRingHom
  have there : (Sp.map r).pt (Sp.pt σ.toRingHom) = Sp.pt b := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (show σ.toRingHom.comp r = b from RingHom.ext k)
  have act := (BettiMarkingLaws.conj h.toDefinesArithmeticTransport
    (Cell.Along.isCart_singleCart c) W.zero s σ.toRingHom k here there (fun _ => rfl)).eq l
  have read (x : W.Mark) (t : ℂ →+* ℂ) (e : (Sp.map r).pt (Sp.pt t) = Sp.pt (W.loc x).toRingHom) (a : I) :
      RingFiber.readFiber r c hs hp i (W.loc x).toRingHom t e (vectorAt hs hp m x a) =
        (Cell.Along.singleCart c).etLift 2 i e (m.b x a) := by
    refine (RingFiber.at_cast r c hs hp i (W.loc x).toRingHom t e (basisAt hs hp m x a)).trans ?_
    erw [basisAt,Basis.map_apply,LinearEquiv.apply_symm_apply]
  apply (RingFiber.readFiber r c hs hp i b σ.toRingHom there).injective
  have e := RingFiber.at_loop r c hs hp sy py i r (RingHom.id ℂ) here σ.toRingHom
    (s' := b) rfl (RingHom.ext k) there (castVector hs hp m l)
  refine e.trans ?_
  rw [show castVector hs hp m l = vectorAt hs hp m W.zero l from rfl,read,map_sum]
  refine act.trans (Finset.sum_congr rfl ?_)
  intro a _
  rw [map_smul]
  exact congrArg (fun v => (A.tr W.zero s (W.via σ.toRingHom k)).val a l • v)
    (read s σ.toRingHom there a).symm


theorem vector_sail (s : W.Mark) (h : m.DefinesRail A)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc s a)
    (e : A.tr W.zero s (W.via σ.toRingHom k) = 1) (l : I) :
    (Z).galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom
      (a := (W.loc W.zero).toRingHom) (b := (W.loc s).toRingHom) rfl
        (RingHom.ext k) (castVector hs hp m l).val = (vectorAt hs hp m s l).val := by
  have z := action_between hs hp m s h σ k l
  rw [e] at z
  simp [Matrix.one_apply,-Hall.loc_zero] at z
  exact congrArg Subtype.val z

#print axioms vector_sail
end AbsoluteHodge.Bridge.RankTest.Tate
