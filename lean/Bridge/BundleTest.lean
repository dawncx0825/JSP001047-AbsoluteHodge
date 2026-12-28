module
public import Bridge.BundlePower
public import Bridge.BundleSum
import OAI.NumberTheory.Transcendence.Geo.An.SFT
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

variable (X : SchFT ℂ) [Smooth X.π] [IsAffine X.X]
  (s : (Sp ℂ).pt ℂ) [Nonempty (X.pt s)] {m : ℕ}

theorem common_origin (dim : ∀ x, X.π.rdim x = m) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → Type) (_ : ∀ i, TopologicalSpace (Y i))
      (V : SchFT ℂ) (p : I → (V ⟶ X)) (o : V.pt s) (u : ∀ i, C(Y i, V.pt s)),
      Smooth V.π ∧ IsAffine V.X ∧ (∀ x, m ≤ V.π.rdim x) ∧
      (∀ i, ConnectedSpace (Y i)) ∧ (∀ i, o ∈ range (u i)) ∧
      (∀ i j, j ≠ i → ∃ x, ((p j).an s).comp (u i) = .const _ x) ∧
      ∀ k : ℤ, Function.Injective (fun x i => pullH ℚ (((p i).an s).comp (u i)) k x) := by
  classical
  obtain ⟨I,ft,Y,top,f,co,inj⟩ := joint_components X s
  let e := Fintype.equivFin I
  obtain ⟨V,p,l,sm,af,d,eq⟩ := tuple_space X s dim (Fintype.card I)
  let y (i : I) : Y i := Classical.arbitrary _
  let x (j : Fin (Fintype.card I)) := f (e.symm j) (y _)
  let g (i : I) (z : Y i) := Function.update x (e i) (f i z)
  have cont (i : I) : Continuous (g i) := by
    apply continuous_pi
    intro j
    by_cases h : j = e i
    · subst j; simpa only [g,Function.update_self] using (f i).continuous
    · simp only [g,Function.update_of_ne h]; exact continuous_const
  let u (i : I) := l.comp (⟨g i,cont i⟩ : C(Y i,_))
  have read (i : I) (z : Y i) (j : I) : ((p (e j)).an s) (u i z) = g i z (e j) :=
    eq _ _
  refine ⟨I,ft,Y,top,V,fun i => p (e i),l x,u,sm,af,d,co,?_,?_,?_⟩
  · intro i
    refine ⟨y i,congrArg l ?_⟩
    have hx : x (e i) = f i (y i) :=
      congrArg (fun j => f j (y j)) (e.symm_apply_apply i)
    change Function.update x (e i) (f i (y i)) = x
    rw [← hx,Function.update_eq_self]
  · intro i j ne
    refine ⟨x (e j),ContinuousMap.ext fun z => ?_⟩
    rw [ContinuousMap.comp_apply,read]
    exact Function.update_of_ne (e.injective.ne ne) _ _
  · have he (i) : ((p (e i)).an s).comp (u i) = f i := by
      refine ContinuousMap.ext fun z => ?_
      rw [ContinuousMap.comp_apply,read]
      exact Function.update_self _ _ _
    simp only [he]
    exact inj

#print axioms common_origin
end AbsoluteHodge.Bridge.Affine

