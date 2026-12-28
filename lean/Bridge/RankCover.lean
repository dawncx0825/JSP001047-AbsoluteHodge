module
public import Bridge.RankHodge
public import Bridge.DeskMap
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof

/-! Trivialize a prescribed finite orbit point by a pointed passage.
The smooth model is allowed to change dimension. Its anchor is injective,
so all ring relations at the chosen point hold already on the new base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Disk OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ArithmeticOrbits
attribute [local instance] binary
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
variable {V : Hall} {L : Dart V}

theorem cover_model (C : EtaleActionCover L) (i : L.I) :
    ∃ (M : Model ⊤) (f : Pass M.toHall V), f.Pointed ∧
      ∃ j : C.T →+* M.A, ∀ x, M.a (j x) = C.fiber V.zero i x := by
  let a := (C.fiber V.zero i).toRingHom
  obtain ⟨_,U,hU,_,hr⟩ := Model.finite_data (K := ⊤) V.zero (fun _ => trivial)
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := V.A) (A := C.T)
  obtain ⟨M,le,inc⟩ := Model.exists_model (K := ⊤) (le_top (a := V.E))
    (hU.union (t.finite_toSet.image a)) (fun _ _ => trivial)
  obtain ⟨f,hf⟩ := hr M le (Set.Subset.trans Set.subset_union_left inc)
  have lift (x : C.T) : ∃ y, M.a y = a x := by
    have e : x ∈ Algebra.adjoin V.A (t : Set C.T) := by rw [ht];trivial
    induction e using Algebra.adjoin_induction with
    | mem x hx => exact inc (.inr ⟨x,hx,rfl⟩)
    | algebraMap x =>
      refine ⟨f.ψ x,?_⟩
      change f.pt M.a x = C.fiber V.zero i (algebraMap V.A C.T x)
      rw [(show f.Pointed from hf).anchored,(C.fiber V.zero i).commutes,V.loc_zero]
      rfl
    | add x y _ _ u v =>
      obtain ⟨r,er⟩ := u
      obtain ⟨s,es⟩ := v
      exact ⟨r+s,by rw [map_add,er,es,map_add]⟩
    | mul x y _ _ u v =>
      obtain ⟨r,er⟩ := u
      obtain ⟨s,es⟩ := v
      exact ⟨r*s,by rw [map_mul,er,es,map_mul]⟩
  choose g hg using lift
  let j : C.T →+* M.A := {
    toFun := g
    map_zero' := M.injective (by rw [hg,map_zero,map_zero])
    map_one' := M.injective (by rw [hg,map_one,map_one])
    map_add' := fun x y => M.injective (by rw [hg,map_add,map_add,hg,hg])
    map_mul' := fun x y => M.injective (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨M,f,hf,j,hg⟩

theorem pin_orbit (L : Dart V) (i : L.I) :
    ∃ (D : Hall) (f : Pass D V), f.Pointed ∧ Function.Injective D.a ∧ ∀ p, L.act (pullAnchor f p) i = i := by
  obtain ⟨C⟩ := Dispatch.of_prerequisites.exists_etaleActionCover L
  obtain ⟨M,f,hf,j,hj⟩ := cover_model C i
  have comm : j.comp (algebraMap V.A C.T) =
      (algebraMap M.A M.A).comp f.ψ := by
    apply RingHom.ext
    intro x
    apply M.injective
    rw [RingHom.comp_apply,hj,(C.fiber V.zero i).commutes,V.loc_zero,
      RingHom.comp_apply,Algebra.algebraMap_self_apply]
    exact congrArg (fun z : V.Pt => z x) hf.anchored.symm
  refine ⟨M.toHall,f,hf,M.injective,fun p => ?_⟩
  let b : Sol (M.loc M.zero).toRingHom M.A := ⟨(M.loc M.zero).toRingHom,fun _ => rfl⟩
  let u := C.fiber (f.lift M.zero) i
  have eq : u.toRingHom = b.toRingHom.comp j := by
    apply RingHom.ext
    intro x
    change C.fiber (f.lift M.zero) i x = M.loc M.zero (j x)
    rw [show f.lift M.zero = V.zero from hf,M.toHall.loc_zero,hj]
  have pb : p.sol b = b := by
    apply Sol.ext
    intro x
    exact (p.sol b).commutes x
  have e := f.toHom.sol_send (f.loc_lift M.zero).symm (f.loc_lift M.zero).symm j comm p u b eq
  rw [pb,← eq] at e
  apply (C.fiber (f.lift M.zero)).injective
  unfold pullAnchor
  change C.fiber _ (L.act (V.moor _ _ (f.sendLift _ _ p)) i) = _
  rw [← C.transport]
  exact Sol.ext (fun x => RingHom.congr_fun e x)

#print axioms pin_orbit
end AbsoluteHodge.Bridge.RankTest
