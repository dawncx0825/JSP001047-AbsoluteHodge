module
public import Bridge.DyadicTower

/-! Comparison between torsion readings on the moving pencil and the common étale chart. -/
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

variable {L : Type} [CommRing L] [Algebra A.H.A[X] L] [Algebra.Etale A.H.A[X] L]
    {N : ℕ} [NeZero N] {i : ℤ}
local notation "g" => Sp.map (algebraMap A.H.A[X] L)
local notation "Y" => single (F₀)

omit [Algebra.Etale A.H.A[X] L] in
theorem chart_at {z : ℂ} (l : A.stalkAt z) (s : (Q₀).sectionAt L z)
    (b : ((Y).bch g).Het (ZMod N) i) (p : Patch A (ZMod N) i) (h : A.covers p.dom z)
    (t : A.line.An (A.H.seat A.H.a)) (et : Sp.pt (((Q₀).point z).comp (Q₀).clockMap) = t.val)
    (e : (g).pt (Sp.pt s.toRingHom) = t.val)
    (u : ∀ x, Paired.fiberIncl A.line (F₀) t x ∈ p.dom)
    (eq : pullH (ZMod N) (Paired.localIncl A.line (F₀) t u) i p.v =
      singleB t.val (ZMod N) i (F₀) (Paired.downstairs e b)) :
    A.readHere l (Paired.restrictClass (Q₀).actual l s b) = p.atMark h := by
  let y := Sp.pt (((Q₀).point z).comp (Q₀).clockMap)
  have hy : A.line.pt y = A.H.seat A.H.a := (congrArg A.line.pt et).trans t.property
  let a' : A.line.An (A.H.seat A.H.a) := ⟨y,hy⟩
  have he : a' = t := Subtype.ext et
  -- Use the equality of line points before comparing the two restrictions.
  subst t
  rw [A.readHere_eq]
  change singleB _ (ZMod N) i (Q₀).main
    ((single (Q₀).main).relEB (ZMod N) i (Sp.pt ((Q₀).point z))
      (l.stalk (ZMod N) i (Paired.restrictClass (Q₀).actual l s b))) = _
  erw [Paired.moving_read (Q₀).actual l s b,A.actual_eq,Along.singleB_pullB_cart]
  let k : (Sp.map (Q₀).clockMap).pt (Sp.pt ((Q₀).point z)) = y :=
    Paired.over_base ((Q₀).point z)
  have fac : (Paired.localIncl A.line (F₀) a' u).comp (A.toPolynomial.an k) =
      A.restrictAt h :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (A.read_val h x).symm)
  unfold Patch.atMark
  erw [← fac,pullH_comp_apply,eq]
  all_goals rfl

theorem near_chart (b : ((Y).bch g).Het (ZMod N) i) (f : ℂ → L →+* ℂ)
    (ef : ∀ᶠ t in 𝓝 0, (f t).comp (algebraMap A.H.A[X] L) = (Q₀).axis t)
    (hf : HolAt (fun t => Sp.pt (f t)) 0)
    {x : (Q₀).closedFiber.Het (ZMod N) i}
    (ex : (Q₀).centerValue f ef.self_of_nhds b = x) :
    ∀ᶠ z in J₀, ∀ s : (Q₀).sectionAt L z, s.toRingHom = f (q z) →
      ∀ (h : A.covers (A.patchOf x).dom z) (l : A.stalkAt z),
        A.readHere l (Paired.restrictClass (Q₀).actual l s b) = (A.patchOf x).atMark h := by
  let p := A.patchOf x
  have e : (g).pt (Sp.pt (f 0)) = c₀ := by rw [Sp.map_pt,Sp.toRingHom_pt,ef.self_of_nhds]
  have ho : p.origin = singleB c₀ (ZMod N) i (F₀) (Paired.downstairs e b) := by
    refine (A.patchOf_origin x).trans ?_
    unfold fromCenter
    erw [ordinary_eq (F₀) c₀ x,← ex]
    exact congrArg (singleB c₀ (ZMod N) i (F₀)) (Paired.center_read e b)
  have near := A.axis_compare f hf ef p.op p.inside b p.v ho
  filter_upwards [near_q.eventually near,(C₀).eventually_good (Q₀).cusp (D₀).zero] with z hz ok
  obtain ⟨e',u,eq⟩ := hz
  intro s es h l
  have es' : (g).pt (Sp.pt s.toRingHom) = Sp.pt ((Q₀).axis (q z)) := by rw [es]; exact e'
  refine A.chart_at l s b p h (A.linePoint (q z)) (congrArg Sp.pt (A.location ok)) es' u ?_
  refine eq.trans ?_
  apply congrArg (singleB _ (ZMod N) i (F₀))
  have lift (d d' : L →+* ℂ) (ed : d = d')
      (k : (g).pt (Sp.pt d) = Sp.pt ((Q₀).axis (q z)))
      (k' : (g).pt (Sp.pt d') = Sp.pt ((Q₀).axis (q z))) :
      Paired.downstairs k b = Paired.downstairs k' b := by subst d'; rfl
  exact lift _ _ es.symm _ _

#print axioms near_chart
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
