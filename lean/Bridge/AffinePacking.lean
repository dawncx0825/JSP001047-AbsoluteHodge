module
public import Bridge.AffineCompact
public import Bridge.AffineAssembly
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth

/-! One product over the original base ring. The two chains can be
assembled independently since Piece is independent of the marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (T P Q Y : SNC W.A) (a : ℕ)

abbrev fourFactors := pairProduct T (pairProduct P (pairProduct Q Y))

def FactorRow (Z : HodgeSystem 2 W I) : Prop :=
  ∃ (e r j k : ℤ) (A B C D E F G : FI)
    (t : HodgeSystem 2 W A) (x : HodgeSystem 2 W B) (u : HodgeSystem 2 W C)
    (y : HodgeSystem 2 W D) (v : HodgeSystem 2 W E) (w : HodgeSystem 2 W F)
    (M : HodgeSystem 2 W G),
    e+r=2*(a:ℤ) ∧ 0 < r ∧ j+k=r ∧
    Piece T.U e t ∧ Piece P.U r x ∧ Piece P.U 0 u ∧
    Piece Q.U j y ∧ Piece Q.U 0 v ∧ Piece Y.U 0 w ∧ Piece Y.U k M ∧
    Z.SQ (middleTwist (t.tensor ((x.tensor (v.tensor w)).sum
      (u.tensor (y.tensor M)))) a)

variable {T P Q Y a}

theorem FactorRow.read {Z : HodgeSystem 2 W I} (h : FactorRow T P Q Y a Z)
    {n : ℕ} {b : Marking W (Fin n) (Cell.single (fourFactors T P Q Y).U) (2*(a:ℤ))}
    {A : HodgeSystem 2 W (Fin n)} (hb : b.DefinesRail A) : Z.SQ (middleTwist A a) := by
  obtain ⟨e,r,j,k,_,_,_,_,_,_,_,t,x,u,y,v,w,M,ht,hr,hk,pt,px,pu,py,pv,pw,pM,sq⟩ := h
  have z := pv.prod pw (add_zero 0) (compatible_product Q Y)
  have m := py.prod pM hk (compatible_product Q Y)
  have s := px.combine z (add_zero r) pu m (zero_add r) hr.ne'
    (compatible_product P (pairProduct Q Y))
  have o := pt.prod s ht (compatible_product T (pairProduct P (pairProduct Q Y)))
  exact sq.trans ((o.2 n b A hb).tensor (HodgeSystem.SQ.refl _))

def PureInterior {S : Scheme.{0}} (X : SnPair S) : Prop :=
  ∃ d : ℕ, ∀ x, X.U.π.rdim x = d

theorem PureInterior.prod {S : Scheme.{0}} {X Y : SnPair S}
    (h : PureInterior X) (k : PureInterior Y) : PureInterior (pairProduct X Y) := by
  obtain ⟨a,x⟩ := h
  obtain ⟨b,y⟩ := k
  refine ⟨a+b,?_⟩
  change ∀ z, (X.U.prod Y.U).π.rdim z = a+b
  intro z
  rw [SFT.rdim_prod,x,y]

def ProductSource (X : Panel 2 W I) (p : ℕ) : Prop :=
  ∃ (T P Q Y : SNC W.A) (a : ℕ), 0 < a ∧
    PureInterior T ∧ PureInterior P ∧ PureInterior Q ∧ PureInterior Y ∧
    FactorRow T P Q Y a (raised (rowPanel X p) p).toHodgeSystem ∧
    FactorRow T P Q Y a (rowPanel X p).toHodgeSystem

theorem ProductSource.ordinary {X : Panel 2 W I} {p : ℕ} (h : ProductSource X p) :
    OrdinarySource X p := by
  obtain ⟨T,P,Q,Y,a,ha,dt,dp,dq,dy,l,r⟩ := h
  let Z := fourFactors T P Q Y
  obtain ⟨d,dim⟩ := dt.prod (dp.prod (dq.prod dy))
  have hz := Compatible.single Z
  obtain ⟨n,m,A,hr⟩ := chooseRail W 2 _ (2*(a:ℤ)) hz
  have fp : IsFP Z.U.π := by constructor
  have qp : IsQuasiProjective Z.U.π := by
    rw [← Z.j.over]
    have := IsProjective.isQuasiProjective Z.bar.π
    exact IsQuasiProjective.comp_isImmersion Z.j.hom Z.bar.π
  exact ⟨Z.U,d,a,n,m,A,ha,inferInstance,qp,fp,dim,hz,hr,l.read hr,r.read hr⟩

abbrev ProductSpreading := CommonSpreading @ProductSource

theorem absolute_of_products (h : ProductSpreading) (c : AffineCusp) : JSP001047 := by
  apply absolute_of_ordinary _ c
  intro V Y proj d dim p n m b X hl hm geo sound hi int H F pt inj
  obtain ⟨D,g,hg,r⟩ := h V Y proj d dim p n m b X hl hm geo sound hi int H F pt inj
  exact ⟨D,g,hg,r.ordinary⟩

#print axioms FactorRow.read
#print axioms ProductSource.ordinary
#print axioms absolute_of_products
#check absolute_of_products
end AbsoluteHodge.Bridge.RankTest
