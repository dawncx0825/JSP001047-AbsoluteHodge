module
public import Bridge.ScreenPPCode
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.EtaleTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths.Fibers
import Mathlib.RingTheory.Etale.Finite
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality

/-! Convergent Puiseux expansion and coefficient transport act naturally on finite étale algebras. Realize the resulting bijections by a single étale path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open CategoryTheory PreGaloisCategory CommAlgCat AlgebraicGeometry PeriodRelations.UniformMeasurement

attribute [local instance] PeriodRelations.Adelic.Relative.Cost.finite_sol

variable {A : Type} [CommRing A] {s t : Setting A} {σ : ℂ →+* ℂ}
  {x y : A →+* ℂ}

lemma follows_equiv (c : Conjugate s t σ) (hx : s.Reports x) (hy : t.Reports y)
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    ∃ f : Sol x B ≃ Sol y B, ∀ u, Follows s t σ u.toRingHom (f u).toRingHom := by
  have ex (u : Sol x B) : ∃ v : Sol y B, Follows s t σ u.toRingHom v.toRingHom := by
    obtain ⟨e,f,hf,ef⟩ := exists_branch hx u
    obtain ⟨v,hv⟩ := (hf.map c).emits hy
    exact ⟨v,e,f,hf,ef,hv⟩
  choose f h using ex
  have inj : Function.Injective f := by
    intro u v e
    obtain ⟨d,F,hF,eu,ea⟩ := h u
    obtain ⟨k,G,hG,ev,eb⟩ := h v
    apply Sol.ext
    have eq : u.toRingHom = v.toRingHom := by
      rw [solution_eq_iff hx hF (show Emits s d F u.toRingHom from eu) hG ev]
      apply (same_map_iff σ).mp
      exact (solution_eq_iff hy (hF.map c) (show Emits t d _ (f u).toRingHom from ea)
        (hG.map c) eb).mp (congrArg Sol.toRingHom e)
    exact fun i => DFunLike.congr_fun eq i
  let := Fintype.ofFinite (Sol x B)
  let := Fintype.ofFinite (Sol y B)
  have card : Fintype.card (Sol x B) = Fintype.card (Sol y B) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact c.card hx hy
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩),h⟩

open EtalePathAction in
lemma transports_route [ConnectedSpace (PrimeSpectrum A)]
    (c : Conjugate s t σ) (hx : s.Reports x) (hy : t.Reports y) :
    ∃ p : Route x y, Transports s t σ p := by
  choose f h using fun B : FiniteEtale.{0} A => follows_equiv c hx hy B
  let g := fun B : FiniteEtale.{0} A =>
    (read x).trans ((f B).trans (read y).symm)
  have nat {B D : FiniteEtale.{0} A} (r : B →ₐ[A] D) (u : Sol (seat x).rv D) :
      g B (u.comp r) = (g D u).comp r := by
    apply Sol.ext
    intro i
    apply (fun h : (g B (u.comp r)).toRingHom = ((g D u).comp r).toRingHom => DFunLike.congr_fun h i)
    apply follows_unique hx (h B (read x (u.comp r)))
    exact (h D (read x u)).comp (RingHom.id A) r.toRingHom r.commutes
  obtain ⟨p,hp,-⟩ := AffinePaths.paths (seat x) (seat y) g nat
  refine ⟨p,hx,hy,c,?_⟩
  intro B _ _ _ _ u
  rw [hp (FiniteEtale.of A B)]
  exact h (FiniteEtale.of A B) (read x u)

end AbsoluteHodge.Bridge.PP
