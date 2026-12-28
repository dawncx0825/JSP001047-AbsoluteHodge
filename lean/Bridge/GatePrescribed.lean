module
public import Bridge.GatePanels

/-! Smooth member with assigned cycles for every sufficiently high
power of a fixed very ample line. Adapted from OrbitRealLayered. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [Field K]
open Scheme.Hom LineBundle
variable {G : SchFT K} {μ J : Type} [Fintype J]
    {D : μ → G.X.IdealSheafData} {T : J → G.X.IdealSheafData}

def ContainsAll (T W : J → G.X.IdealSheafData) (g : G.X.Raw) : Prop :=
  ∀ {Z : Scheme.{0}} (z : Z ⟶ G.X),
    (∀ i, T i ≤ z.ker ∨ W i ≤ z.ker) → z.rawMap g = 0

theorem prescribed [Infinite K] [IsProper G.π] (h : G.π.SNC (Sum.elim D T))
    (dim : ∀ z, G.π.rdim z < 2 * Fintype.card J)
    {L : G.X.Line} (ha : L.IsVeryAmple G.π) :
    ∀ᶠ n : ℕ in atTop, ∃ (g : G.X.Raw) (I : G.X.IdealSheafData)
      (W : J → G.X.IdealSheafData), (L^n).Reg g ∧
      (∀ x, I.stalk x = Ideal.span {g x}) ∧ G.π.SNC (Option.elim · I D) ∧
      G.π.SNC (Sum.elim (Sum.elim D T) W) ∧
      (∀ i, IsAffineOpen (W i).support.compl) ∧ ContainsAll (G := G) T W g := by
  have ht : G.π.SNC T := h.restrict (e := Sum.inr) Sum.inr_injective
  choose M t rt et using fun i => (ht.isCartier i).exists_line
  filter_upwards [eventually_all.mpr fun i => ha.isAmple.eventually_isVeryAmple_mul (M i)⁻¹ G.π]
    with n am
  obtain ⟨w,rw',W,I,ew,sn,reg,ei,hI⟩ := ample h dim et rt am
  refine ⟨_,I,W,reg,ei,hI,sn,?_,?_⟩
  · intro i
    have eq : IsHypersurface (G.closedImm (W i)).hom (w i) :=
      ⟨inferInstance,by rw [ker_closedImm]; exact ew i⟩
    rw [← G.ker_closedImm (W i),eq.compl]
    exact (am i).isAmple.isAffineOpen G.π (rw' i)
  · intro Z z hz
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


#print axioms prescribed
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
