module
public import Bridge.SharpQuotient
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt
variable {W : Hall} {X B S : Type}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace S]
    {P : VanPacket X B} {g : C(S,P.good)} {l : C(S,W.Pt)}
variable {E : Type} [TopologicalSpace E] {C : Cage W}
    {Z Y : SchFT C.W.A} {L : C(S,C.W.Pt)}
    {n : ℤ} {a : ℤ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {V : HodgeSystem 2 C.W I} {R : HodgeSystem 2 C.W J}

theorem core_cut [PathConnectedSpace S] (i : Y ⟶ Z) [IsClosedImmersion i.hom]
    (m : Marking C.W J (single Y) n) (hm : m.DefinesRail R)
    (u : (R.tensor (HodgeSystem.tate 2 C.W a)).Map V) (epi : u.Epi)
    (pol : V.IntegralVariation 0)
    (ker : ∀ v, u.β *ᵥ v = 0 ↔ Restricted i m C.W.zero v)
    (F : Disk.Projection P g L Z) (mem : ∀ q, (F.src q).support ∈ range i.hom)
    (t : S) (e : C.W.loc C.W.zero = L t) (vert : ∀ s, C.baseHom.pt (L s) = C.baseHom.pt (L t))
    (φ : C(X,E)) (y : C(Z.pt (C.W.seat (L t)),E)) (hy : IsHomeomorph y)
    (square : y.comp (F.atPoint t) = φ.comp (subVal (P.Y (g t))))
    (emb : IsEmbedding (φ.comp (subVal (P.Y (g t)))))
    (onto : ∀ z : Z.pt (C.W.seat (L t)), z.val.support ∈ range i.hom →
      y z ∈ range (φ.comp (subVal (P.Y (g t)))))
    (sur : Function.Surjective (pullH ℚ φ n))
    {b : P.good} {N : Type} {γ : N → πpath b b}
    (sharp : SharpVariation (coreTr P (n+1) ∘ γ)) (cap : Captures g γ) :
    IrredAtHome C V.toArithmeticSystem := by
  obtain ⟨D,eq⟩ := lift_cut i F mem
  rw [← point_cut i F D eq t] at square
  have hd := compare_range i D t φ y hy square emb onto
  refine core_quotient D m hm.toDefinesArithmeticTransport u epi e vert pol sharp cap ?_
  intro v
  rw [ker]
  have nv : narrow (.id (R.tensor (HodgeSystem.tate 2 C.W a))) *ᵥ v = fun j => v (j,()) := by
    funext j
    change ((1 : Matrix _ _ ℚ) *ᵥ v) (j,()) = _
    rw [one_mulVec]
  simp only [readout,LinearMap.comp_apply,mulVecLin_apply,nv]
  have h := compare_read i D t φ y hy hd square sur e
    ((m.b C.W.zero).equivFun.symm (fun j => v (j,())))
  rw [Module.Basis.equivFun_symm_apply,D.linear] at h
  unfold Restricted
  rw [Module.Basis.equivFun_symm_apply]
  exact h.symm

#print axioms core_cut
end AbsoluteHodge.Bridge.Affine.Pencil
