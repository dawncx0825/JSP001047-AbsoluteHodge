module
public import Bridge.SharpSweep
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
variable {W : Hall} {Y : SchFT W.A} {i : ℤ} {J : Type} [Fintype J]
    (m : Marking W J (single Y) i)
local notation "L₀" => W.seat.comp W.loc

def readFiber (x : W.Mark) : (J → ℚ) ≃ₗ[ℚ] cohom ℚ (Y.pt (L₀ x)) i :=
  (m.b x).equivFun.symm.trans (singleB (W.seat (W.loc x)) ℚ i Y)

theorem constant_read (h : Etale.BettiStiff (single Y)) (p : C(↑unitInterval,W.Mark))
    (u : (single Y).probeB ((L₀).comp p) ℚ i) :
    ∃ v : J → ℚ, ∀ t, readFiber m (p t) v = singleB (L₀ (p t)) ℚ i Y
      ((single Y).evB ℚ i ((L₀).comp p) t rfl u) := by
  choose w hw using fun j => m.flat p j
  let v := (m.b (p 0)).equivFun ((single Y).evB ℚ i ((L₀).comp p) 0 rfl u)
  have eq : ∑ j, v j • w j = u := by
    apply ((h.comp L₀).bijective ℚ i p 0 (.interval _) rfl).1
    change (single Y).evB ℚ i ((L₀).comp p) 0 rfl (∑ j, v j • w j) =
      (single Y).evB ℚ i ((L₀).comp p) 0 rfl u
    rw [map_sum]
    simp only [map_smul,hw]
    rw [← Module.Basis.equivFun_symm_apply]
    exact (m.b (p 0)).equivFun.symm_apply_apply _
  refine ⟨v,fun t => ?_⟩
  rw [← eq]
  simp only [readFiber,LinearEquiv.trans_apply,Module.Basis.equivFun_symm_apply,
    map_sum,map_smul,hw]
  rfl

#print axioms constant_read
def portion (Y : SchFT W.A) (D : Set (Y.X.pt ℂ)) (x : W.Pt) :=
  ∀ y : Y.pt (W.seat x), y.val ∈ D

variable {D : Set (Y.X.pt ℂ)}

def toPortion {x : W.Pt} (h : portion Y D x) : C(Y.pt (W.seat x),D) :=
  ⟨fun y => ⟨_,h y⟩,continuous_subtype_val.subtype_mk _⟩

theorem portion_path (h : Etale.BettiStiff (single Y)) (p : C(↑unitInterval,W.Mark))
    (hp : ∀ t, portion Y D (W.loc (p t))) (u : cohom ℚ D i) :
    ∃ v : J → ℚ, ∀ t, readFiber m (p t) v = pullH ℚ (toPortion (hp t)) i u := by
  let f := (L₀).comp p
  let a : C((SFT.anProbe f).obj Y,D) :=
    ⟨fun z => ⟨z.val.1,hp z.val.2 ⟨z.val.1,z.property⟩⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let w := (singleS (SFT.anProbe f) ℚ i Y).symm (pullH ℚ a i u)
  obtain ⟨v,hv⟩ := constant_read m h p w
  refine ⟨v,fun t => (hv t).trans ?_⟩
  let T := Functor.whiskerLeft (SFT.anOver (Sp W.A)) (SpaceOver.ev f t rfl)
  have he : singleB (L₀ (p t)) ℚ i Y ((single Y).evB ℚ i f t rfl w) =
      pullH ℚ (T.app Y).hom i (singleS (SFT.anProbe f) ℚ i Y w) :=
    singleS_natS (SFT.anFunctor (L₀ (p t))) ℚ _ w
  erw [he,LinearEquiv.apply_symm_apply,← pullH_comp_apply]
  rfl

#print axioms portion_path
variable [DecidableEq J] {R : ArithmeticSystem 2 W J}

theorem portion_shift (hm : m.DefinesArithmeticTransport R) {s t : W.Mark}
    (d : W.loc s = W.loc t) (v : J → ℚ) (hs : portion Y D (W.loc s))
    (ht : portion Y D (W.loc t)) (u : cohom ℚ D i)
    (es : readFiber m s v = pullH ℚ (toPortion hs) i u)
    (et : readFiber m t v = pullH ℚ (toPortion ht) i u) :
    (R.shift s t d).val *ᵥ v = v := by
  have move {x y : W.Pt} (e : x = y) (f : portion Y D x) (g : portion Y D y) :
      Marking.remark (X := single Y) e
        ((singleB (W.seat x) ℚ i Y).symm (pullH ℚ (toPortion f) i u)) =
        (singleB (W.seat y) ℚ i Y).symm (pullH ℚ (toPortion g) i u) := by
    subst y; rfl
  have k := move d hs ht
  rw [← es,← et] at k
  simp only [readFiber,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at k
  apply (m.b t).equivFun.symm.injective
  rw [← k]
  have lin {x y : W.Pt} (e : x = y) (b : J → (single Y).HB (W.seat x) ℚ i) :
      Marking.remark (X := single Y) e (∑ j, v j • b j) =
      ∑ j, v j • Marking.remark (X := single Y) e (b j) := by subst y; rfl
  simp only [Module.Basis.equivFun_symm_apply,lin,hm.shift,
    mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (v _)]

#print axioms portion_shift
end AbsoluteHodge.Bridge.Affine.Pencil
