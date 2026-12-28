module
public import Bridge.AffineFixed
public import Bridge.GenericPass
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent

/-! Factor a finite stage through a pointed smooth base change.
The comparison on the original coefficients is an equality of ring maps. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
set_option maxHeartbeats 900000
variable (H : Hall) {K : Type} [Field K] [Algebra H.A K]

theorem refine_stage (s : K →+* ℂ) (e : s.comp (algebraMap H.A K) = H.a.toRingHom)
    (z : Finset K) :
    let T := stage H.A K z
    ∃ (D : Hall) (F : Pass D H) (ρ : T →+* D.A), F.Pointed ∧ Function.Injective D.a ∧
      ρ.comp (algebraMap H.A T) = F.ψ ∧
      (Sp.map ρ).pt (D.seat (D.loc D.zero)) = (Sp.map T.val.toRingHom).pt (Sp.pt s) := by
  let T := stage H.A K z
  obtain ⟨D,F,hF,hi,hz⟩ := Disk.generic_pass H (fun i : z => s i.val)
  have cover (x : K) (hx : x ∈ T) : ∃ y, D.a y = s x := by
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact hz ⟨x,h⟩
    | algebraMap x =>
      refine ⟨F.ψ x,?_⟩
      exact (congrArg (fun a : H.Pt => a x) hF.anchored).trans (DFunLike.congr_fun e x).symm
    | add x y _ _ a b =>
      obtain ⟨u,hu⟩ := a
      obtain ⟨v,hv⟩ := b
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
    | mul x y _ _ a b =>
      obtain ⟨u,hu⟩ := a
      obtain ⟨v,hv⟩ := b
      exact ⟨u*v,by rw [map_mul,hu,hv,map_mul]⟩
  let t := s.comp T.val.toRingHom
  choose v hv using show ∀ x : T, ∃ y, D.a y = t x from fun x => cover x x.property
  let ρ : T →+* D.A := {
    toFun := v
    map_zero' := hi (by rw [hv,map_zero,map_zero])
    map_one' := hi (by rw [hv,map_one,map_one])
    map_add' := fun x y => hi (by rw [hv,map_add,map_add,hv,hv])
    map_mul' := fun x y => hi (by rw [hv,map_mul,map_mul,hv,hv]) }
  refine ⟨D,F,ρ,hF,hi,?_,?_⟩
  · ext x
    apply hi
    exact (hv _).trans ((DFunLike.congr_fun e x).trans
      (congrArg (fun a : H.Pt => a x) hF.anchored).symm)
  · rw [D.loc_zero]
    change (Sp.map ρ).pt (Sp.pt D.a.toRingHom) = _
    rw [Sp.map_pt,Sp.map_pt,Sp.toRingHom_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext hv)

#print axioms refine_stage
end AbsoluteHodge.Bridge.Affine
