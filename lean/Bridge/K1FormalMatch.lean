module
public import Bridge.K1WindFrame
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock

/-! Only the initial node turns. All arithmetic vertices after the
start are fixed under rotation, and the column at the auxiliary point
does not change. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems PuiseuxBounds
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {j : B.B}

lemma rotate_many {r : L.InitialConstraint e j none} {A : L.G j}
    (rotate : (HodgeBounds.tint e 1).comp r.π = (L.F j).push A r.π) (n : ℕ) :
    (HodgeBounds.tint e n).comp r.π = (L.F j).push (A ^ n) r.π := by
  induction n with
  | zero =>
    rw [pow_zero,Torsor.push_one]
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply]
    ext i
    simp [twist_coeff]
  | succ n ih =>
    rw [pow_succ',Torsor.push_mul,← ih]
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply,twist_iterate,← RingHom.comp_apply (HodgeBounds.tint e 1) r.π,rotate]
    rfl

lemma wind_order {r : L.InitialConstraint e j none} (h : L.Pinned r) :
    (L.grip j).wind ^ e.val = 1 := by
  obtain ⟨A,rot⟩ := rotate_reed r
  have clean : (L.F j).push (A ^ e.val) r.π = r.π := by
    rw [← rotate_many rot e.val]
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply]
    ext i
    simp [twist_coeff,tateRoot_pow]
  have id : A ^ e.val = 1 := (r.unique_push r).unique (Reed.ext clean)
    (Reed.ext ((L.F j).push_one _))
  rw [← rotate_grip h rot,← map_pow,id,map_one]

lemma formal_match (L : WindingLayout B a) : L.FormalMatch := by
  intro t e m classical_or_norm pinned n
  have motion := (PuiseuxBounds.Principle.of_prerequisites root_law).motion V.sheet
  have action (j : B.B) (x) (hx : t.g.Has (B.key j) x) :
      ∃ A, (HodgeBounds.tint e n).comp (m.rig.startsAt j x hx).π =
        (L.F j).push A (m.rig.startsAt j x hx).π ∧
        (x = none → L.red j A = (L.grip j).wind ^ n) ∧ (x ≠ none → A = 1) := by
    cases x with
    | none =>
      obtain ⟨A,hA⟩ := rotate_reed (m.rig.start j)
      exact ⟨A^n,rotate_many hA n,fun _ => by rw [map_pow,rotate_grip (pinned j) hA],
        fun h => (h rfl).elim⟩
    | some x =>
      exact ⟨1,rotate_other _ n,(fun h => nomatch h),fun _ => rfl⟩
  refine ⟨⟨?_,?_,?_⟩,action⟩
  · intro j i k
    exact Reed.linesUp motion (m.rig.startsAt j _ (t.g.has_node _ i k)) classical_or_norm
  · exact RingHom.ext (twist_constant e n)
  · intro j i
    choose A act start fixed using fun k => action j _ (t.g.has_node _ i k)
    refine ⟨A,act,start (0 : t.g.Node (B.key j) i) ?_,?_⟩
    · rw [RouteSelection.node,(t.g.L.stem (B.key j) i).start]
      rfl
    · have last : t.g.node (B.key j) i (Fin.last _) ≠ none := by
        rw [RouteSelection.node,(t.g.L.stem (B.key j) i).last]
        exact nofun
      rw [fixed _ last,map_one,Matrix.GeneralLinearGroup.coe_one,Matrix.one_mulVec]
      rfl

end AbsoluteHodge.Bridge.K1
