module
public import Bridge.AffinePointed
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

variable (X : SchFT ℂ) [Smooth X.π] [IsAffine X.X]
  (s : (Sp ℂ).pt ℂ) [Nonempty (X.pt s)] {m : ℕ}
theorem tuple_space (dim : ∀ x, X.π.rdim x = m) (n : ℕ) :
    ∃ (V : SchFT ℂ) (p : Fin n → (V ⟶ X)) (l : C(Fin n → X.pt s, V.pt s)),
      Smooth V.π ∧ IsAffine V.X ∧ (∀ x, m ≤ V.π.rdim x) ∧ ∀ x i, (p i).pt (l x) = x i := by
  induction n with
  | zero =>
    exact ⟨X,Fin.elim0,.const _ (Classical.arbitrary _),inferInstance,inferInstance,
      fun x => (dim x).ge,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨V,p,l,sm,af,d,eq⟩ := ih
    let a := SFT.fst X V
    let b := SFT.snd X V
    let f (x : Fin (n+1) → X.pt s) := pairPt (x 0) (l (fun i => x i.succ))
    have h : Continuous f := continuous_pairPt (continuous_apply _)
      (l.continuous.comp (continuous_pi fun _ => continuous_apply _))
    have : Smooth a.hom := MorphismProperty.of_isPullback (P := @Smooth)
      (prod_pb X V).flip inferInstance
    have : IsAffineHom a.hom := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (prod_pb X V).flip inferInstance
    refine ⟨X.prod V,Fin.cases a (fun i => b ≫ p i),⟨f,h⟩,?_,isAffine_of_isAffineHom a.hom,?_,?_⟩
    · rw [← a.over]; infer_instance
    · intro x
      rw [← a.over,Scheme.Hom.rdim_comp,dim]
      omega
    · intro x i
      induction i using Fin.cases with
      | zero => exact congrArg Prod.fst ((prodPtHomeo X V s).apply_symm_apply (x 0,l (fun i => x i.succ)))
      | succ i =>
        simp only [Fin.cases_succ,pt_comp]
        have e : b.pt (f x) = l (fun i => x i.succ) :=
          congrArg Prod.snd ((prodPtHomeo X V s).apply_symm_apply (x 0,l (fun i => x i.succ)))
        exact (congrArg (p i).pt e).trans (eq _ i)

#print axioms tuple_space
end AbsoluteHodge.Bridge.Affine

