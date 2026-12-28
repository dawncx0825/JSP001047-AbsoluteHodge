module
public import Bridge.SharpCut
public import Bridge.SharpIncidence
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
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)
variable {κ X : Type} [Fintype κ] [TopologicalSpace X]
    {G : VanPacket X (Arc.Space κ)} {d : Option κ → (ambient M).X.Raw}

theorem Ramified.sharp (K : Primitive Q) (A : Incidence W M d G)
    (p : Option κ → Polynomial W.A)
    (st : ∀ y, P.I.stalk y = Ideal.span {varying (ambient M) d p y})
    {S : Set ℂ} [PathConnectedSpace S] (one : 1 ∈ S) (ok : S ⊆ unobstructed Q.C)
    (g : C(S,G.good)) (c : ℂ → ℂ) (ne : ∀ z : S, c z.val ≠ 0)
    (val : ∀ (z : S) i, Polynomial.eval₂ W.a.toRingHom (z.val^Q.r) (p i) =
      c z.val * Arc.component (g z).val i)
    {b : G.good} {N : Type} {γ : N → πpath b b}
    (sharp : SharpVariation (G.tr ℚ ((M.d : ℤ)+1) ∘ γ)) (cap : Captures g γ) :
    IrredAtHome Q.C K.V.toArithmeticSystem := by
  have := Q.closed
  let t : S := ⟨1,one⟩
  let F := liftHost Q A ok g
  have mem (q : G.probe g) : (F.src q).support ∈ range Q.arrow.hom := by
    rw [Q.test d p st ok q.val.2 (g q.val.2).val (ne _) (val _) _ (F.square q)]
    have e : Q.toAmbient.pt (F.src q) = (A.proj q.val.1).val := liftHost_read Q A ok g q
    rw [e]
    exact (A.image _ _).mp ⟨⟨q.val.1,q.property⟩,rfl⟩
  refine sharp_cut Q.arrow Q.m Q.rail K.out K.epi K.pol (K.ker _) F mem t
    (strand_at_one ok Q.one one) (fun z => (fixed_base ok z).trans (fixed_base ok t).symm)
    A.proj (compareHost Q ok t) (hostPoint Q ok t).isHomeomorph (host_square Q A ok g t)
    (A.embed _) ?_ A.surj sharp cap
  intro z hz
  exact (A.image _ _).mpr ((Q.test d p st ok t (g t).val (ne t) (val t) _
    z.property).mp hz)

#print axioms Ramified.sharp
end AbsoluteHodge.Bridge.Affine.Pencil
