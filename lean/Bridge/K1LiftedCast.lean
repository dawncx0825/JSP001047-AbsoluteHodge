module
public import Bridge.K1JetLegs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open ShearCalibration SurfaceMetric Equiv Filter
open scoped Alphabet UpperHalfPlane
set_option maxHeartbeats 1900000
variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {W : WindingLayout b a} {e : ℕ+} {t : Tent V} {i : I} {p : a.Choice i}
    {u : t.Seat} {m : W.LoopData t e} {c c' : b.Cast p u} {F : ThermalInput}
    {η : ℝ}

def LiftedCast (c : b.Cast p u) : Prop :=
  ∀ j, ∃ (z : HyperbolicMarking (b.f j).P (a.place p u.s))
    (x : ∀ k, t.g.Node (b.key j) k → ℍ), ∀ k n, z.loft.mark (x k n) = c.node j k n

theorem lift_cast (c : b.Cast p u) : ∃ c' : b.Cast p u, c'.y = c.y ∧ LiftedCast c' := by
  classical
  let : Hull := Hull.holds
  let : Keel := Keel.holds
  let : Plank := Plank.of_prerequisites
  have hb (j) : (b.f j).P.base (c.y j) = a.place p u.s := congrArg Prod.fst (c.at_start j)
  choose z start using fun j => (b.f j).punctured.stands (a.place p u.s) (c.y j) (hb j)
  have node (j k n) : ∃ x : ℍ, (z j).loft.mark x = c.node j k n ∨
      (n ≠ 0 ∧ (b.f j).P.co ((z j).loft.mark x) = (b.f j).P.co (c.node j k n)) := by
    by_cases h : n = 0
    · subst n
      exact ⟨(z j).start,.inl ((start j).trans (c.zero j k).symm)⟩
    have base : (b.f j).P.base (c.node j k n) = a.place p u.s :=
      congrArg Prod.fst (c.at_node j k n)
    have mem := (b.f j).P.mem (c.node j k n)
    rw [base] at mem
    obtain ⟨x,hx⟩ := (z j).fleet.surj ⟨_,mem⟩
    refine ⟨x,.inr ⟨h,?_⟩⟩
    refine ((z j).loft.over x).trans ?_
    exact Prod.ext base.symm (congrArg Subtype.val hx)
  choose x hx using node
  refine ⟨⟨c.y,c.at_start,fun j k n => (z j).loft.mark (x j k n),?_,?_⟩,rfl,
    fun j => ⟨z j,x j,fun _ _ => rfl⟩⟩
  · intro j k n
    refine Eq.trans ?_ (c.at_node j k n)
    exact (hx j k n).elim (congrArg (b.f j).P.co) And.right
  · intro j k
    exact ((hx j k 0).resolve_right (fun h => h.1 rfl)).trans (c.zero j k)

theorem loops_agree (D : W.Hears t p e) (house : House t a) (hp : a.TunedIn p t.g)
    (valid : m.Valid) (hy : c'.y = c.y) :
    betti_loops m c' F η = betti_loops m c F η := by
  funext rev n l
  let σ := W.relabel p u.s u.z c.y
  let s := D.performance m.rig (u.audible e)
  let L := pageLen F.B n
  let d := parts F η n l
  have one (v : b.Cast p u) (hv : v.y = c.y) :
      s.loop m.kits t.normalize t.C L l d rev =
        backbeat σ (betti_loops m v F η rev n l) := by
    unfold σ
    rw [← hv]
    apply backbeat_of_intertwining
    exact shift_loop 1 t.C L l d valid.ready (betti_match W m D house hp valid u v) rev
  exact (backbeat σ).injective ((one c' hy).symm.trans (one c rfl))

#print axioms lift_cast
#print axioms loops_agree
end AbsoluteHodge.Bridge.K1
