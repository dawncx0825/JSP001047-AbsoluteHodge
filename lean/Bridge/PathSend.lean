module
public import Bridge.PathMeet
public import Bridge.PathPatch
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-! Restrict a fixed representative to a path in the moving pencil.
The Betti marking is flat, so its nearby coordinates stay constant. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Walk
set_option maxHeartbeats 1500000
attribute [local instance] AnRegular.assembled

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (T : Patch M)
local notation "H₀" => A.Q.H
local notation "J₀" => comap Complex.im atTop

def footprint (x : (H₀).Mark) : Set ((A.alongFiber x).total.pt (A.alongFiber x).s) :=
  Subtype.val ⁻¹' T.U

def place (x : (H₀).Mark) : C(A.footprint T x,T.U) :=
  ⟨fun v => ⟨v.val.val,v.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def localClass (x : (H₀).Mark) : cohom ℚ (A.footprint T x) M.d :=
  pullH ℚ (A.place T x) M.d (πH ℚ (subVal T.E) M.d T.y)

def whole : C(↥(A.through.pt ⁻¹' T.U),T.U) :=
  ⟨fun v => ⟨_,v.property⟩,(A.through.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩

def wholeClass : cohom ℚ (A.through.pt ⁻¹' T.U) M.d :=
  pullH ℚ (A.whole T) M.d (πH ℚ (subVal T.E) M.d T.y)

theorem sends_patch (x : (H₀).Mark) (h : T.At (A.route.lift x)) (v : Fin A.Q.rank → ℚ) :
    A.Sends x (T.read h) v ↔ A.Gives x (A.localClass T x) v := by
  have op : IsOpen (A.footprint T x) := T.op.preimage continuous_subtype_val
  have s : (A.alongFiber x).special ⊆ A.footprint T x := fun u hu => h.sub ⟨u,hu⟩
  have e : pullH ℚ (subIncl s) M.d (A.localClass T x) =
      (A.alongFiber x).central ℚ M.d (T.read h) := by
    rw [localClass,← pullH_comp_apply]
    exact T.absolute h
  exact ⟨fun k => A.sends_gives x k op s e, fun g => ⟨_,op,s,_,e,g⟩⟩

theorem local_eq {x : (H₀).Mark} {z : ℂ} (h : A.Reaches T.U x z)
    (k : A.Meets x (A.footprint T x) z) :
    pullH ℚ (A.meetMap x k) M.d (A.localClass T x) =
    pullH ℚ (toPortion h.2) M.d (A.wholeClass T) := by
  rw [localClass,wholeClass,← pullH_comp_apply,← pullH_comp_apply]
  rfl

variable (q : C(↑unitInterval,A.Q.H.Mark))

theorem along_path {z : ℂ} (h : ∀ t, A.Reaches T.U (q t) z) :
    ∃ v : Fin A.Q.rank → ℚ, ∀ t, readFiber A.Q.m (A.penOver (q t) z) v =
      pullH ℚ (toPortion (h t).2) M.d (A.wholeClass T) := by
  let := BettiMarkingLaws.holds
  have st := BettiMarkingLaws.solid A.Q.admissible.2
  let f : C(↑unitInterval,A.Q.C.sky) :=
    ⟨fun t => ⟨(q t,z),(h t).1⟩,(q.continuous.prodMk continuous_const).subtype_mk _⟩
  exact portion_path A.Q.m st (A.Q.T.onSky.comp f) (fun t => (h t).2) (A.wholeClass T)

theorem send_path (h : ∀ t, T.At (A.route.lift (q t)))
    (near : ∀ᶠ z in J₀, ∀ t, A.Reaches T.U (q t) z)
    (s t : unitInterval) (v : Fin A.Q.rank → ℚ) (hs : A.Sends (q s) (T.read (h s)) v) :
    A.Sends (q t) (T.read (h t)) v := by
  have g := (A.sends_patch T (q s) (h s) v).mp hs
  apply (A.sends_patch T (q t) (h t) v).mpr
  unfold Gives at g ⊢
  filter_upwards [g,near] with z hz hz' k
  obtain ⟨w,hw⟩ := A.along_path T q hz'
  have a : A.Meets (q s) (A.footprint T (q s)) z :=
    ⟨(hz' s).1,fun y => (hz' s).2 y⟩
  have e : v = w := (readFiber A.Q.m (A.penOver (q s) z)).injective
    ((hz a).trans ((A.local_eq T (hz' s) a).trans (hw s).symm))
  rw [e,hw t,A.local_eq T (hz' t) k]

#print axioms send_path
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
