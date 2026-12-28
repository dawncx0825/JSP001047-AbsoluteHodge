module
public import Bridge.DyadicNearby
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-! Read the étale chart used for transport on its underlying variety, on
the central fiber, and on the actual moving fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Paired
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti Cell
set_option maxHeartbeats 520000
attribute [local instance] AnRegular.assembled ZigComparison.assembled

variable {R : Type} [Ring R] {i : ℤ}
    {S T : Scheme.{0}} {u : S ⟶ T} {A : Cell (SFT T)} {Y : SFT T}

def downstairs {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t)
    (b : (A.bch u).Het R i) : A.HB t R i :=
  ((A.isCart_bc _).pullBEquiv R i h).symm ((A.bch u).EB s R i b)

theorem down_read {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t)
    (b : (A.bch u).Het R i) :
    (A.bc u).pullB R i h (downstairs h b) = (A.bch u).EB s R i b :=
  ((A.isCart_bc _).pullBEquiv R i h).apply_symm_apply _

def chartClass (b : ((single Y).bch u).Het R i) : Et.cohom R (Y.baseChange u).X i :=
  singleEX (SFT.forget S) R i (Y.baseChange u)
    (pullEX (SFT.forget S) R i (mapSingleIso (SFT.baseChangeFunctor u) Y).inv b)

theorem chart_read {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t)
    (b : ((single Y).bch u).Het R i) :
    pullH R ((Y.cart u).an h) i (singleB t R i Y (downstairs h b)) =
      Arch.EB (Y.baseChange u).π s R i (chartClass b) := by
  rw [← Along.singleB_pullB_cart,Along.singleCart_bc]
  let e := mapSingleIso (SFT.baseChangeFunctor u) Y
  refine (congrArg (singleB s R i (Y.baseChange u)) (Along.pullB_lcomp R i h
    ((single Y).bc u) e.inv (downstairs h b))).trans ?_
  refine (congrArg (fun v => singleB s R i (Y.baseChange u) (Cell.pullB s R i e.inv v))
    (down_read h b)).trans ?_
  have hh := EB_pullEX s R i e.inv b
  exact ((EB_singleEX s R i (Y.baseChange u)
    (pullEX (SFT.forget S) R i e.inv b)).trans
      (congrArg (singleB s R i (Y.baseChange u)) hh)).symm

theorem center_read {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t)
    (b : (A.bch u).Het R i) :
    A.relEB R i t (((A.isCart_bc u).lift (A.bc t.hom) s.hom
      (show s.hom ≫ u = t.hom by rw [← h];rfl)).pullHet R i b) = downstairs h b := by
  let l : (Arch.toGeomPt t).Lift u := ⟨s.hom,by rw [← h];rfl⟩
  apply ((A.isCart_bc _).bijective_pullB R i h).injective
  rw [down_read]
  exact (A.isCart_bc u).relEB_germ l (pt_idC s) h b

variable {F D B : Type} [CommRing F] [CommRing D] [CommRing B]
    [Algebra F D] [Algebra F B] {x : B →+* ℂ}
    {X : Cell (SchFT F)} {U : Cell (SchFT B)}
    (a : Along U X (Sp.map (algebraMap F B)))
    (l : U.Leg (Arch.toGeomPt (Sp.pt x)))
    {N : ℕ}

local notation "m" => algebraMap F B
local notation "j" => algebraMap F D

theorem over_chart (s : Sol (x.comp m) D) :
    (Sp.map j).pt (Sp.pt s.toRingHom) = Sp.pt (x.comp m) := by
  rw [Sp.map_pt,Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext s.commutes)

theorem over_base (x : B →+* ℂ) : (Sp.map m).pt (Sp.pt x) = Sp.pt (x.comp m) := by
  rw [Sp.map_pt,Sp.toRingHom_pt]

theorem moving_read (s : Sol (x.comp m) D) (b : (X.bch (Sp.map j)).Het (ZMod N) i) :
    U.relEB (ZMod N) i (Sp.pt x) (l.stalk (ZMod N) i (restrictClass a l s b)) =
      a.pullB (ZMod N) i (over_base x) (downstairs (over_chart s) b) := by
  apply (l.cart.bijective_pullB _ _ (pt_idC (Sp.pt x))).injective
  rw [l.cart.relEB_stalk]
  unfold restrictClass
  let L := (X.isCart_bc (Sp.map j)).lift (l.arrow.comp a) (Sp.map s.toRingHom)
    (show Sp.map s.toRingHom ≫ Sp.map j = Sp.map x ≫ Sp.map m by
      rw [← Sp.map_comp, ← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext s.commutes))
  have h : Sp.map s.toRingHom ≫ Sp.map j = Sp.map x ≫ Sp.map m := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext s.commutes)
  have e : L.base ≫ (X.bc (Sp.map j)).base = l.arrow.base ≫ a.base := by
    exact ((X.isCart_bc (Sp.map j)).lift_base (l.arrow.comp a) (Sp.map s.toRingHom) h).trans
      (Along.comp'_base ..)
  refine (L.EB_pullHet (ZMod N) i (pt_idC (Sp.pt s.toRingHom)) b).trans ?_
  refine (congrArg (L.pullB (ZMod N) i (pt_idC (Sp.pt s.toRingHom)))
    (down_read (over_chart s) b).symm).trans ?_
  exact Along.pullB_square (ZMod N) i (pt_idC (Sp.pt s.toRingHom))
    (over_chart s) (pt_idC (Sp.pt x)) (over_base x) h e _

#print axioms moving_read
#print axioms center_read
#print axioms chart_read
end AbsoluteHodge.Bridge.Disk.Shore.Paired
