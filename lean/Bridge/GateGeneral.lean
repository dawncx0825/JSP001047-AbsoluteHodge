module
public import Bridge.GateDescent
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle
variable {R 𝕜 : Type} [CommRing R] [Infinite R] [Field 𝕜] (φ : R →+* 𝕜) (inj : Function.Injective φ)
variable {G : SchFT R} {μ J : Type} [Fintype J]
    {D : μ → G.X.IdealSheafData} {T : J → G.X.IdealSheafData}
    {Y : Scheme.{0}} {p : Y ⟶ Sp 𝕜} {u : Y ⟶ G.X}

omit [Infinite R] in
theorem aff_section [IsProper G.π] {I : G.X.IdealSheafData} {t : G.X.Raw}
    {L : G.X.Line} (am : L.IsVeryAmple G.π)
    (reg : L.Reg t) (et : ∀ x, I.stalk x = Ideal.span {t x}) :
    IsAffineOpen I.support.compl := by
  have eq : IsHypersurface (G.closedImm I).hom t :=
    ⟨inferInstance,by rw [ker_closedImm];exact et⟩
  rw [← G.ker_closedImm I,eq.compl]
  exact am.isAmple.isAffineOpen G.π reg

include inj in
theorem general_member [IsProper G.π] [QuasiCompact p]
    (pb : IsPullback u p G.π (Sp.map φ))
    (h : p.SNC (Sum.elim (fun i => (D i).comap u) (fun i => (T i).comap u)))
    {t : J → G.X.Raw} {A : J → G.X.Line}
    (et : ∀ i x, (T i).stalk x = Ideal.span {t i x})
    (rt : ∀ i, (A i).Reg (t i))
    (dim : ∀ z, p.rdim z < 2 * Fintype.card J)
    {L : G.X.Line} (ha : L.IsVeryAmple G.π) :
    ∀ᶠ n : ℕ in atTop, ∃ (g : G.X.Raw) (I : G.X.IdealSheafData)
      (W : J → G.X.IdealSheafData), (L^n).Reg g ∧
      (∀ x, I.stalk x = Ideal.span {g x}) ∧
      p.SNC (Option.elim · (I.comap u) (fun i => (D i).comap u)) ∧
      p.SNC (Sum.elim (Sum.elim (fun i => (D i).comap u) (fun i => (T i).comap u))
        (fun i => (W i).comap u)) ∧
      (∀ i, (W i).FG) ∧ (∀ i, IsAffineOpen (W i).support.compl) ∧
      ∀ {Z : Scheme.{0}} (z : Z ⟶ G.X), (∀ i, T i ≤ z.ker ∨ W i ≤ z.ker) →
        z.rawMap g = 0 := by
  filter_upwards [eventually_all.mpr fun i => ha.isAmple.eventually_isVeryAmple_mul (A i)⁻¹ G.π]
    with n am
  obtain ⟨w,W,I,rw',ew,reg,ei,sn,hI⟩ := paired_over φ inj pb h dim et rt am
  refine ⟨_,I,W,reg,ei,hI,sn,fun i => fg_line (rw' i) (ew i),
    fun i => aff_section (am i) (rw' i) (ew i),?_⟩
  intro Z z hz
  change z.rawMap (∑ i, t i * w i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul]
  rcases hz i with a|a
  · have eq : IsHypersurface (G.closedImm (T i)).hom (t i) :=
      ⟨inferInstance,by rw [ker_closedImm]; exact et i⟩
    rw [(eq.le_ker_iff z).mp (by rw [ker_closedImm];exact a),zero_mul]
  · have eq : IsHypersurface (G.closedImm (W i)).hom (w i) :=
      ⟨inferInstance,by rw [ker_closedImm]; exact ew i⟩
    rw [(eq.le_ker_iff z).mp (by rw [ker_closedImm];exact a),mul_zero]



#print axioms general_member
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
