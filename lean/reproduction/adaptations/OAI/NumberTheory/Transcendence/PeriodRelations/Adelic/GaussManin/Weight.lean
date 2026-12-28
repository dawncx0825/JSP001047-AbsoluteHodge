module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.GoodPairs
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Lefschetz.Support
import OAI.NumberTheory.Transcendence.Lefschetz.ProbeRetract
import OAI.NumberTheory.Transcendence.Lefschetz.Union
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Weight filtration

* Disk stability by stiffness + unions.
* For constancy of W in disk markings, restricting classes to
  any path between the points, use a retraction of pairs from the path
  probe to each fiber and the topological Leray weight criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory Betti Set Topology Function

namespace Weight
open SpaceOver

section

variable {B : Type} [TopologicalSpace B] {P Q : SpaceOver B}

structure Pairing (j : P ⟶ Q) : Prop where
  embedding : IsEmbedding j.hom
  proper : IsProperMap Q.π
  sep : IsSeparatedMap Q.π
  move : ∀ y, CanMove Q.π (range j.hom) y

variable {j : P ⟶ Q} (h : Pairing j)
  {T : Type} [TopologicalSpace T]
include h

lemma Pairing.rigid (p : C(T,B)) : P.Rigid p :=
  rigid_embedding_proof j h.embedding h.proper h.sep (fun y _ => h.move y)

end
end Weight
namespace Pair

open AlgebraicGeometry Cell Weight

variable {i w : ℤ} {S B : Scheme.{0}} {T : Type} [TopologicalSpace T]

variable [StiffGeometry] (X : SnPair S) (p : C(T,S.pt ℂ))

-- See Lefschetz/StiffGeometry
lemma pairing : Pairing ((SFT.anOver S).map X.j) where
  embedding := X.j.hom.isEmbedding_pt
  proper := StiffGeometry.proper X.bar.π
  sep := X.bar.π.isSeparatedMap_pt
  move y := by
    change CanMove X.bar.π.pt (range X.j.hom.pt) y
    let P (f : X.Label → Prop) := ∀ i, ¬ f i
    have e : range (X.j.hom.pt (A := ℂ)) =
        {y | P (fun i => y.support ∈ (X.D i).support)} := by
      rw [X.j.hom.range_pt_support]
      exact Set.ext (fun _ => X.range _)
    rw [e]
    exact (X.snc.sncAt _).canMove P

end Pair
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
