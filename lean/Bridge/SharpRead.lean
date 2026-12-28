module
public import Bridge.SharpLift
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
variable {W : Hall} {Y Z : SchFT W.A} {X B S : Type}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace S]
    {P : VanPacket X B} {g : C(S,P.good)} {l : C(S,W.Pt)}

variable {E : Type} [TopologicalSpace E] (i : Y ⟶ Z) (D : Disk.Projection P g l Y)
    (t : S) (φ : C(X,E)) (y : C(Z.pt (W.seat (l t)),E))

theorem compare_range [IsClosedImmersion i.hom] (hy : IsHomeomorph y)
    (square : y.comp ((i.an (W.seat (l t))).comp (D.atPoint t)) =
      φ.comp (subVal (P.Y (g t))))
    (emb : IsEmbedding (φ.comp (subVal (P.Y (g t)))))
    (onto : ∀ z : Z.pt (W.seat (l t)), z.val.support ∈ range i.hom →
      y z ∈ range (φ.comp (subVal (P.Y (g t))))) :
    IsHomeomorph (D.atPoint t) := by
  rw [← square] at emb
  refine isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨IsEmbedding.of_comp (D.atPoint t).continuous
      (y.comp (i.an (W.seat (l t)))).continuous emb,fun v => ?_⟩
  obtain ⟨x,hx⟩ := onto (i.an (W.seat (l t)) v) (by
    change (i.hom.pt v.val).support ∈ _
    rw [support_pt]
    exact mem_range_self ..)
  rw [← square] at hx
  exact ⟨x,(i.isEmbedding_an _).injective (hy.injective hx)⟩

theorem compare_read {n : ℤ} (hy : IsHomeomorph y) (hd : IsHomeomorph (D.atPoint t))
    (square : y.comp ((i.an (W.seat (l t))).comp (D.atPoint t)) =
      φ.comp (subVal (P.Y (g t))))
    (sur : Function.Surjective (pullH ℚ φ n))
    {x : W.Pt} (e : x = l t) (v : (single Y).HB (W.seat x) ℚ n) :
    (∃ u, pullH ℚ (subVal (P.Y (g t))) n u = D.read t e v) ↔
    ∃ w, pullB (W.seat x) ℚ n (singleMap i) w = v := by
  subst x
  let s := W.seat (l t)
  have eq (a : cohom ℚ E n) :
      pullH ℚ (subVal (P.Y (g t))) n (pullH ℚ φ n a) = D.read t rfl v ↔
      pullH ℚ (i.an s) n (pullH ℚ y n a) = singleB s ℚ n Y v := by
    rw [← pullH_comp_apply,← square,pullH_comp_apply,pullH_comp_apply]
    exact (pullH_bijective ℚ _ hd n).injective.eq_iff
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,rfl⟩ := sur u
    refine ⟨(singleB s ℚ n Z).symm (pullH ℚ y n a),(singleB s ℚ n Y).injective ?_⟩
    rw [singleB_pullB,LinearEquiv.apply_symm_apply]
    exact (eq a).mp hu
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha⟩ := (pullH_bijective ℚ _ hy n).surjective (singleB s ℚ n Z w)
    refine ⟨_,(eq a).mpr ?_⟩
    rw [ha,← singleB_pullB,hw]

#print axioms compare_range
#print axioms compare_read
end AbsoluteHodge.Bridge.Affine.Pencil
