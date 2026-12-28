module
public import Bridge.OrbitRealPairResidue
public import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
public import OAI.NumberTheory.Transcendence.Geo.Betti.Tautness

/-! Closed excision for one component of the special fiber. Keep the
other components in the boundary of the pair. -/
@[expose] public noncomputable section
set_option maxHeartbeats 620000
namespace AbsoluteHodge.Bridge.Disk.Slide
open OAI.NumberTheory.Transcendence Betti Topology Set
open scoped unitInterval
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

structure Corner (D : Set X) (E Y : Set Z) (s : C(X,Z)) : Prop where
  inside : E ⊆ Y
  hits : ∀ x, s x ∈ Y
  edge : ∀ x, s x ∈ E ↔ x ∈ D
  cover : ∀ z ∈ Y, z ∈ E ∨ z ∈ range s

namespace Corner
variable {D : Set X} {E Y : Set Z} {s : C(X,Z)} (A : Corner D E Y s)

def point : C(X,Y) := ⟨fun x => ⟨_,A.hits x⟩,s.continuous.subtype_mk _⟩

def mark : C(D,E) := subMap s (fun x h => (A.edge x).mpr h)

theorem excises (hs : IsClosedEmbedding s) :
    Excises A.mark (subVal D) (subIncl A.inside) A.point := by
  refine ⟨fun _ => rfl,fun _ _ e => Subtype.ext (congrArg (fun a : Y => a.val) e),
    Subtype.val_injective,?_,?_⟩
  · intro z x e
    have he : z.val = s x := congrArg (fun a : Y => a.val) e
    exact ⟨⟨x,(A.edge x).mp (he ▸ z.property)⟩,Subtype.ext he.symm,rfl⟩
  · intro z hz
    obtain ⟨x,hx⟩ := (A.cover _ z.property).resolve_left (fun h => hz ⟨⟨_,h⟩,rfl⟩)
    exact ⟨x,Subtype.ext hx,fun y hy => hs.injective ((congrArg (fun a : Y => a.val) hy).trans hx.symm)⟩

variable (R : Type) [Ring R] (i : ℤ)

def read : relCohom R (subIncl A.inside) i →ₗ[R] subH R D i :=
  relPullH R _ _ A.point A.mark rfl i

theorem read_bijective (hs : IsClosedEmbedding s) (hd : IsClosed D) (he : IsClosed E)
    (hx : BettiRegular X) (hy : BettiRegular Y) (hE : BettiRegular E) (hD : BettiRegular D) :
    Function.Bijective (A.read R i) := by
  have hi : IsClosedEmbedding (subIncl A.inside) :=
    IsClosedEmbedding.of_comp (g := Subtype.val) .subtypeVal he.isClosedEmbedding_subtypeVal
  have ha : IsClosedEmbedding A.point :=
    IsClosedEmbedding.of_comp (g := Subtype.val) .subtypeVal hs
  exact (pull_proper_excision R hy hE hx hD (A.excises hs) hi.isProperMap
    hd.isClosedEmbedding_subtypeVal.isProperMap ha.isProperMap ha.injective.isSeparatedMap).qiso i

def trace (p : C(X × I,Z)) (h0 : ∀ x, p (x,0) = s x) (h1 : ∀ x, p (x,1) ∈ E)
    (hp : ∀ x ∈ D, ∀ t, p (x,t) ∈ E) :
    Trace (subVal D) (subIncl A.inside) (subVal Y) A.point A.mark where
  start := rfl
  finish := ⟨fun x => ⟨_,h1 x⟩,by exact (p.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  run := p
  edge := ⟨fun z => ⟨_,hp z.1 z.1.property z.2⟩,by
    exact (p.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩
  along := rfl
  left := ContinuousMap.ext fun x => (h0 x).symm
  right := rfl
  low := ContinuousMap.ext fun x => Subtype.ext (h0 x.val).symm
  high := rfl

end Corner
end AbsoluteHodge.Bridge.Disk.Slide
