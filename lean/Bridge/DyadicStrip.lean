module
public import Bridge.DyadicAxis

/-! Open neighborhoods and the two projections of the moving pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Betti Disk Disk.Shore Cell
open Topology Scheme.pt Polynomial Analytic
attribute [local instance] AnRegular.assembled ZigComparison.assembled ArtinKit.assembled Ramified.clockAlg
set_option maxHeartbeats 2200000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)
local notation "D₀" => A.Q.H
local notation "C₀" => A.Q.C
local notation "T₀" => A.Q.T
local notation "H₀" => A.Q.rail.toDefinesArithmeticTransport.ready
local notation "J₀" => comap Complex.im atTop
namespace PencilModel

abbrev pen (z : ℂ) := (T₀).atZ (D₀).zero z
abbrev pin (z : ℂ) := (C₀).W.loc (A.pen z)
abbrev stalkAt (z : ℂ) := (single (Q₀).main).Leg ((C₀).W.port (A.pin z))

def defaultLeg (z : ℂ) : A.stalkAt z :=
  ⟨_,(single (Q₀).main).bc _,(single (Q₀).main).isCart_bc _⟩

theorem near_q : Tendsto q (comap Complex.im atTop) (𝓝 0) := by
  rw [q_eq]
  exact (Function.Periodic.qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds

theorem near_sector {r : ℝ} (hr : 0 < r) : ∀ᶠ z in J₀, z ∈ sector r := by
  filter_upwards [near_q.eventually (Metric.ball_mem_nhds (0 : ℂ) hr)] with z hz
  exact (show ‖q z‖ < r by simpa only [Metric.mem_ball,dist_zero_right] using hz)

theorem large_im : (comap Complex.im atTop).NeBot :=
  by simp [comap_neBot_iff_compl_range, Complex.im_surjective.range_eq]

def toPolynomial : SFT.Cart (Sp.map (Q₀).clockMap) (Q₀).main (F₀) where
  hom := ((A.sweep.fibers.cart (Sp.map (Q₀).k.ψ)).comp
    ((F₀).cart (Sp.map (travel A.sweep.F A.sweep.C)))).hom
  pb := by
    unfold Ramified.clockMap
    rw [Sp.map_comp]
    exact ((A.sweep.fibers.cart (Sp.map (Q₀).k.ψ)).comp
      ((F₀).cart (Sp.map (travel A.sweep.F A.sweep.C)))).pb

theorem actual_eq : (Q₀).actual = Along.singleCart A.toPolynomial := by
  unfold Ramified.actual Along.singleCart
  rw [Along.single_comp']
  rfl

theorem project_eq : A.toPolynomial.hom ≫ A.outer = A.through := by
  have first := (SFT.comm_baseChange ((family (Y₀)).closedImm A.sweep.I)
    (Sp.map (travel A.sweep.F A.sweep.C))).pb
  have last := (SFT.comm_baseChange (SFT.Hom.baseChange ((family (Y₀)).closedImm A.sweep.I)
    (Sp.map (travel A.sweep.F A.sweep.C))) (Sp.map (Q₀).k.ψ)).pb
  have e : A.toPolynomial.hom ≫ incl A.sweep.I = (Q₀).arrow.hom ≫ (Q₀).toFamily.hom :=
    (last.paste_horiz first).w
  unfold outer through back Ramified.toAmbient
  rw [← Category.assoc,e]
  simp only [Category.assoc]

def openPart (U : Set A.strip) : Set ((Q₀).main.X.pt ℂ) :=
  {x | ∃ v : U, v.val.val = A.toPolynomial.hom.pt x}

def readPart (U : Set A.strip) : C(A.openPart U,U) where
  toFun z := z.property.choose
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (A.toPolynomial.hom.continuous_pt.comp continuous_subtype_val).congr fun z =>
      z.property.choose_spec.symm

variable {U V : Set A.strip} {z : ℂ}
abbrev covers (U : Set A.strip) (z : ℂ) := portion (Q₀).main (A.openPart U) (A.pin z)
abbrev restrictAt (h : A.covers U z) := (A.readPart U).comp (toPortion h)

theorem read_val (h : A.covers U z) (x) :
    (A.restrictAt h x).val.val = A.toPolynomial.hom.pt x.val :=
  (toPortion h x).property.choose_spec

theorem restrict_sub (h : A.covers U z) (k : A.covers V z) (le : U ⊆ V) :
    (subIncl le).comp (A.restrictAt h) = A.restrictAt k :=
  ContinuousMap.ext fun x => Subtype.ext (Subtype.ext ((A.read_val h x).trans (A.read_val k x).symm))

theorem location (hz : (C₀).Good (D₀).zero z) :
    ((Q₀).point z).comp (Q₀).clockMap = (Q₀).axis (q z) := by
  rw [Ramified.point,(Q₀).clock_read _ (((T₀).base _ _ hz).trans (D₀).loc_zero),(T₀).w _ _ hz]
  rfl

theorem cover_sector (op : IsOpen U)
    (sub : ∀ x, Paired.fiberIncl A.line (F₀) (A.linePoint 0) x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (C₀).r ((D₀).loc (D₀).zero) ∧ ∀ z ∈ sector r, A.covers U z := by
  have := projective (M.baseChange A.F.ψ)
  have := projective_total A.sweep.I
  have := IsProjective.isProper (F₀).π
  let f : A.strip → A.line.An (A.H.seat A.H.a) :=
    (F₀).π.an (π := ((F₀).post A.line).π) (π' := A.line) rfl
  have closed : IsClosedMap f := ((F₀).π.isProperMap_an rfl).isClosedMap
  have near := closed.eventually_nhds_fiber (A.linePoint 0) (p := fun x => x ∈ U) (by
    intro x hx
    exact op.eventually_mem (sub ⟨x.val,congrArg Subtype.val hx⟩))
  have ht : Tendsto A.linePoint (𝓝 0) (𝓝 (A.linePoint 0)) :=
    tendsto_subtype_rng.mpr (Q₀).axis_hol.continuousAt.tendsto
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ht.eventually near)
  have h0 := (C₀).r_pos (Q₀).cusp ((D₀).loc (D₀).zero)
  refine ⟨min ε _,lt_min hε h0,min_le_right _ _,?_⟩
  intro z hz y
  have hh := lt_min_iff.mp (show ‖q z‖ < min ε _ from hz)
  have h : (Sp.map (Q₀).clockMap).pt (Sp.pt ((Q₀).point z)) = Sp.pt ((Q₀).axis (q z)) := by
    rw [Sp.map_pt,Sp.toRingHom_pt,A.location hh.2]
  let x := A.toPolynomial.an h y
  have hx := he (show q z ∈ Metric.ball (0:ℂ) ε by rw [Metric.mem_ball,dist_zero_right]; exact hh.1)
  exact ⟨⟨Paired.fiberIncl A.line (F₀) (A.linePoint (q z)) x,
    hx _ (Subtype.ext x.property)⟩,rfl⟩

theorem tube_square {i : ℤ} (N : Nearby.Extension (overMark M W.zero).special i)
    (h : A.covers (A.stripTube N) z) (k : portion (Q₀).main (tubeDomain A N) (A.pin z)) :
    (A.tubeRead N).comp (A.restrictAt h) = (inTube A N).comp (toPortion k) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change A.outer.pt (A.restrictAt h x).val.val = _
  rw [A.read_val h x,← pt_comp,A.project_eq]
  exact (toPortion k x).property.choose_spec.symm

#print axioms cover_sector
#print axioms tube_square
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
