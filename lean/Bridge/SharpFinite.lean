module
public import Bridge.SharpLocalModel
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix
open Topology
open Disk.Arc Scheme.pt
attribute [local instance] AnRegular.assembled
variable {W : Hall} [Algebra ℚ W.A] {M : AffineCompactification W.A}
    {ι : Type} [Fintype ι] {d : Option ι → (ambient M).X.Raw} {D : Data ι W.A}
    {J : (ambient M).X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {linearSection (ambient M) d D x})
    (s : W.A →ₐ[ℚ] ℂ) (base : ∀ t, s t = W.a t)
    (G : VanPacket (cone W M d) (Arc.Space ι)) (param : ∀ x, G.f x = x.val.2)

include st base param in
theorem finite_fiber (hx : atPoint s D ∈ G.good) : MVFinite (G.Y ⟨_,hx⟩) := by
  let b : G.good := ⟨_,hx⟩
  let A := coneIncidence d G param
  have e : Set.range (A.proj.comp (subVal (G.Y b))) =
      (ambient M).anSet (W.seat W.a) J.support := by
    ext y
    rw [A.image,SFT.mem_anSet]
    change _ ↔ y.val.support ∈ J.support
    rw [mem_support_iff_stalk_ne_top,st,Ne,Ideal.span_singleton_eq_top,
      ← eval_ne_zero_iff,not_ne_iff]
    have c (i : Option ι) : component b.val i = W.a (component D i) := by
      cases i <;> exact base _
    have hy : (ambient M).π.pt y.val = Sp.pt W.a.toRingHom := y.property
    simp only [sectionValue,linearSection,map_sum,map_mul,eval_spCoord,hy,Sp.toRingHom_pt,c]
    rfl
  have emb := (A.embed b).toHomeomorph
  have fin : MVFinite (Set.range (A.proj.comp (subVal (G.Y b)))) := by
    rw [e]
    let L : Fiber W.A := ⟨M,W.seat W.a,(overMark M W.zero).u⟩
    exact L.closed_finite J.support.isClosed
  exact fin.homeomorph emb.symm

theorem core_finite {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (F : VanPacket X B) {b : F.good} (h : MVFinite (F.Y b)) (n : ℤ) :
    Module.Finite ℚ (coreAt F n b) := by
  have := MVFinite.finite ℚ ℚ h (n-1)
  let f := δH ℚ (subVal (F.Y b)) (sub_add_cancel n 1)
  have e := exact_δH_πH ℚ (subVal (F.Y b)) (sub_add_cancel n 1)
  apply Module.Finite.of_surjective
    (f.codRestrict (coreAt F n b) fun x => e.apply_apply_eq_zero x)
  intro y
  obtain ⟨z,hz⟩ := (e y.val).mp y.property
  exact ⟨z,Subtype.ext hz⟩

#print axioms finite_fiber
#print axioms core_finite
end AbsoluteHodge.Bridge.Affine.Pencil
