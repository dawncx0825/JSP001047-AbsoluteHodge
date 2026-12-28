module
public import Bridge.RelativeProgram
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]
variable {A B D : Data ι R} {u : Option ι → R[X]} {s : R →ₐ[ℚ] ℂ}
    {U : Set (Space ι)} {x : U} {m : ℕ} {γ : Fin m → πpath x x}

theorem Program.tracks (p : Program A B D u s U γ) (ho : IsOpen U)
    (cut : Through (atPoint s D) U) (n : ℕ) (hn : n ≠ 0) (E : Set ℂ) (fin : Eᶜ.Finite)
    (one : 1 ∈ E) :
    ∃ (S : Set ℂ) (f : C(S,U)), 1 ∈ S ∧ S ⊆ E ∧ Sᶜ.Finite ∧
      PathConnectedSpace S ∧ Captures f γ ∧ (∀ z : S, p.factor.eval (z.val^n) ≠ 0) ∧
      ∀ (z : S) i, eval₂ (s : R →+* ℂ) (z.val^n) (coeff A B D u i) =
        p.factor.eval (z.val^n) * component (f z).val i := by
  let G := good (atPoint s A) (atPoint s B) (atPoint s D) p.b p.k U n
  have ok := p.cap.2.2.1
  have hg : Gᶜ.Finite := finite_bad _ _ _ _ _ cut ok n
  have go : 1 ∈ G := (Arc.one _ _ _ _ _ cut ok n).property
  have : PathConnectedSpace G := Arc.connected _ _ _ _ _ cut ok n
  let L := p.factor.comp (X ^ n)
  have v : L.eval 1 = 1 := by rw [eval_comp,Polynomial.eval_pow,eval_X,one_pow,p.unit_one]
  have nz : L ≠ 0 := fun e => zero_ne_one (by rw [e,eval_zero] at v;exact v)
  let S := (G ∩ E) ∩ {z | ¬ L.IsRoot z}
  have sf : Sᶜ.Finite := by
    unfold S
    rw [compl_inter,compl_inter]
    exact (hg.union fin).union ((finite_setOfPred_isRoot nz).subset fun _ h => not_not.mp h)
  have so : 1 ∈ S := ⟨⟨go,one⟩,by simp [IsRoot,v]⟩
  have sub : S ⊆ G := fun _ h => h.1.1
  obtain ⟨conn,cap⟩ := retain_loops (good_open _ _ _ _ _ ho n) sub sf so _
    (p.cap.2.2.2.2.2.2 n hn)
  refine ⟨S,_,so,fun _ h => h.1.2,sf,conn,cap,fun z => ?_,fun z i => p.value_at z.property.1.1.1 i⟩
  have h : ¬ L.IsRoot z.val := z.property.2
  unfold IsRoot L at h
  rwa [eval_comp,Polynomial.eval_pow,eval_X] at h

#print axioms Program.tracks
end AbsoluteHodge.Bridge.Affine.Pencil
