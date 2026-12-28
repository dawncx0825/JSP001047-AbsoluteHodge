module
public import Bridge.SharpHost
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial
variable {R : Type} [CommRing R] {P : Type} [TopologicalSpace P] (s : P → R →+* ℂ)
    (hc₀ : ∀ a, Continuous fun p => s p a) (b : P) {Y : SchFT R}

include hc₀ in
theorem near_moving [IsProjective Y.π] (I : (family Y).X.IdealSheafData)
    (U : Set (Y.X.pt ℂ)) (op : IsOpen U)
    (h : ∀ x : Y.X.pt ℂ, Y.π.pt x = Sp.pt (s b) →
      ((I.comap (sectionAt Y 0)).stalk x.support ≠ ⊤) → x ∈ U) :
    ∀ᶠ t in 𝓝 (b, (0 : ℂ)), ∀ z : (family Y).X.pt ℂ,
      (family Y).π.pt z = Sp.pt (eval₂RingHom (s t.1) t.2) →
      z.support ∈ I.support → (projY Y).pt z ∈ U := by
  have : IsProjective (family Y).π := IsProjective.of_isPullback (Y.cart (Sp.map (C : R →+* R[X]))).pb
    (inferInstance : IsProjective Y.π)
  let B := {z : (family Y).X.pt ℂ | z.support ∈ I.support ∧ (projY Y).pt z ∉ U}
  have closed : IsClosed B := (I.support.isClosed.preimage continuous_support).inter
    (op.isClosed_compl.preimage (projY Y).continuous_pt)
  have := IsProjective.isProper (family Y).π
  have hc := ((family Y).π.isProperMap_pt.isClosedMap B closed).isOpen_compl
  have ec : Continuous fun t : P × ℂ => Sp.pt (eval₂RingHom (s t.1) t.2) := by
    apply Sp.continuous_pt
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n a =>
      simp only [coe_eval₂RingHom,eval₂_monomial]
      exact ((hc₀ a).comp continuous_fst).mul (show Continuous fun t : P × ℂ => t.2 ^ n by fun_prop)
  have mem : Sp.pt (eval₂RingHom (s b) 0) ∈ ((family Y).π.pt '' B)ᶜ := by
    rintro ⟨z,⟨hz,bad⟩,eq⟩
    have base : Y.π.pt ((projY Y).pt z) = Sp.pt (s b) := by
      rw [(Y.cart (Sp.map Polynomial.C)).pb.pt_comm,eq,Sp.map_pt,Sp.toRingHom_pt]
      exact congrArg Sp.pt (RingHom.ext fun x => eval₂_C _ _)
    have same : (sectionAt Y 0).pt ((projY Y).pt z) = z := by
      apply (Y.cart (Sp.map Polynomial.C)).pb.pt_ext
      · rw [← pt_comp,section_proj,pt_id]
      · have e : sectionAt Y 0 ≫ (family Y).π = Y.π ≫ Sp.map (evalRingHom 0) :=
          (Y.cart (Sp.map (C : R →+* R[X]))).pb.lift_snd ..
        rw [← pt_comp,e,pt_comp,base,eq,Sp.map_pt,Sp.toRingHom_pt]
        congr 1
        apply Polynomial.ringHom_ext
        · intro x; simp
        · simp
    apply bad
    apply h _ base
    rw [← mem_support_iff_stalk_ne_top,support_comap]
    change sectionAt Y 0 ((projY Y).pt z).support ∈ I.support
    rw [← support_pt,same]
    exact hz
  filter_upwards [(ec.tendsto (b,0)).eventually (hc.eventually_mem mem)] with t ht z e hz
  exact by_contra fun bad => ht ⟨z,⟨hz,bad⟩,e⟩

#print axioms near_moving
end AbsoluteHodge.Bridge.Affine.Pencil
