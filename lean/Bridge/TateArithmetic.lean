module
public import Bridge.TateRational
public import Bridge.TateSpread
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import Bridge.TateGalPair
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {S : SchFT W.A} (hs : Smooth S.π) (hp : IsProjective S.π)
    {i j : ℤ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (m : Marking W I (Cell.single S) i) (n : Marking W J (Cell.single S) j)
    {A : HodgeSystem 2 W I} {M : HodgeSystem 2 W J}
local notation "Z" => asQP S hs hp
local notation "P" => ℚ_[2]

theorem dimension {d : ℕ} (dim : ∀ z, S.π.rdim z = d) : (Z).Dim d := by
  have := asSchIso_left S
  change SmoothOfRelativeDimension d (asSch S).scheme.hom
  rw [← asSchIso_over S,Scheme.Hom.smoothOfRelativeDimension_iff_rdim]
  refine ⟨inferInstance,fun z => ?_⟩
  rw [Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,dim,zero_add]

def HodgePairings : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
    ∀ (Y : SchFT H.A) (a : Smooth Y.π) (b : IsProjective Y.π)
      (p q : ℕ), (asQP Y a b).Dim (p+q) →
    ∀ (l n : ℕ) [Nonempty (Fin l)]
      (u : Marking H (Fin l) (Cell.single Y) (2*(p:ℤ)))
      (v : Marking H (Fin n) (Cell.single Y) (2*(q:ℤ)))
      (U : HodgeSystem 2 H (Fin l)) (V : HodgeSystem 2 H (Fin n)),
      u.DefinesRail U → v.DefinesRail V →
      ∀ s, ((V.tensor (line H q)).fiber s).IsHom
        ((U.tensor (line H p)).dual.fiber s)
        ((inflate (gram a b u v)).map (algebraMap ℚ ℂ))

theorem arithmetic_done (h : HodgePairings) : ProjectivePairings := by
  intro H inj Y a b d dim p n t m A r l u M v
  have hd := dimension a b dim
  have le := degree_bound a b hd m
  have eq : p+(d-p) = d := by omega
  have he : (asQP Y a b).Dim (p+(d-p)) := by rw [eq]; exact hd
  exact ⟨gram a b m u,gram_surj a b m u hd (by omega),
    h H inj Y a b p (d-p) he n l m u A M r v,gram_action a b m u he r v⟩

theorem absolute_of_hodge (g : DegreeTwo) (h : HodgePairings) (c : AffineCusp) :
    JSP001047 := absolute g (arithmetic_done h) c

#print axioms arithmetic_done
#print axioms absolute_of_hodge
#check absolute_of_hodge
end AbsoluteHodge.Bridge.RankTest.Tate
