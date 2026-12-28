module
public import Bridge.DeskModel

/-! Recover a pointed map from finite generators with prescribed values. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open GeometricPeriods (Tin)
open scoped Cardinal

variable {K : IntermediateField ℚ ℂ}

namespace Model

theorem injective (M : Model K) : Function.Injective M.a :=
  fun x y e => M.inj (Subtype.ext (by rw [M.eq,M.eq,e]))

variable {H : Hall} {s : H.Mark}

theorem factor (M : Model K) (le : H.E ≤ M.E)
    (h : Set.range (H.loc s) ⊆ Set.range M.a) :
    ∃ f : Pass M.toHall H, f.lift M.zero = s := by
  choose f hf using fun r => h (Set.mem_range_self r)
  let ψ : H.A →+* M.A :=
    { toFun := f
      map_zero' := M.injective (by rw [hf,map_zero,map_zero])
      map_one' := M.injective (by rw [hf,map_one,map_one])
      map_add' := fun x y => M.injective (by rw [hf,map_add,map_add,hf,hf])
      map_mul' := fun x y => M.injective (by rw [hf,map_mul,map_mul,hf,hf]) }
  let m : Hom M.toHall H := {
    ψ := ψ
    le := le
    comm := fun x => M.injective (by
      change M.a (f _) = M.a _
      rw [hf,(H.loc s).commutes,M.a.commutes];rfl) }
  obtain ⟨g,_,hg⟩ := m.through M.zero s (by rw [M.toHall.loc_zero];exact Sol.ext hf)
  exact ⟨g,hg⟩

theorem finite_data (s : H.Mark) (h : ∀ a, H.loc s a ∈ K) :
    H.E ≤ K ∧ ∃ T : Set ℂ, T.Finite ∧ T ⊆ K ∧
      ∀ M : Model K, H.E ≤ M.E → T ⊆ Set.range M.a →
        ∃ f : Pass M.toHall H, f.lift M.zero = s := by
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  refine ⟨?_,_,t.finite_toSet.image (H.loc s),?_,?_⟩
  · intro x hx
    have e := h (algebraMap H.E H.A ⟨x,hx⟩)
    rw [(H.loc s).commutes] at e
    exact e
  · rintro _ ⟨x,_,rfl⟩
    exact h x
  intro M le inc
  apply M.factor le
  rintro _ ⟨r,rfl⟩
  have e : r ∈ Algebra.adjoin H.E (t : Set H.A) := by rw [ht];trivial
  induction e using Algebra.adjoin_induction with
  | mem x hx => exact inc ⟨x,hx,rfl⟩
  | algebraMap x =>
    exact ⟨algebraMap M.E M.A (IntermediateField.inclusion le x),by
      rw [M.a.commutes,(H.loc s).commutes];rfl⟩
  | add x y _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
  | mul x y _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u*v,by rw [map_mul,hu,hv,map_mul]⟩

end Model
end AbsoluteHodge.Bridge.Disk
