module
public import Bridge.KernelClockCap
public import Bridge.KernelBoundary
/-! The exterior used in global vanishing restricts to the moving
closed part over a disk avoiding the roots of the auxiliary polynomial. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Topology Polynomial Scheme.Hom Scheme.pt
open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K} {W : SchFT K}
    {I J : (family Y).X.IdealSheafData} (a : forget (total I) ⟶ W) [IsOpenImmersion a.hom]
    {U : Set ℂ} (ne : 1 ∉ U)

theorem cut {v : (family Y).X.Raw} (l : ∀ x, J.stalk x = Ideal.span {v x})
    {L : Y.X.Line} (ha : ((projY Y).lineMap L).Reg v)
    {q : K[X]} (nq : ∀ z ∈ U, q.eval₂ s z ≠ 0)
    (x : clock s a ⁻¹' U) : x.val ∈ exterior s I a v q ↔
    (incl I).pt (back s a ne x).val ∈ seam I J := by
  let y := back s a ne x
  have eq : (family Y).π.pt ((incl I).pt y.val) = point s (tick s a x).val := by
    rw [← pt_comp,show incl I ≫ (family Y).π = (total I).π from ((family Y).closedImm I).over]
    exact ticking s a ne x
  have nz := (unit_at (Z := family Y) s eq q).mpr (nq _ (tick s a x).property)
  rw [support_pt] at nz
  have h : IsUnit ((family Y).π.spCoord q (incl I y.val.support)) :=
    (isUnit_rawMap _ _ _).mpr nz
  have m : ((incl I).pt y.val).support ∈ I.support := (total_hit I _).mp (mem_range_self ..)
  change x.val ∈ exterior s I a v q ↔
    (((incl I).pt y.val).support ∈ I.support ∧ ((incl I).pt y.val).support ∈ J.support)
  rw [and_iff_right m,mem_support_iff_stalk_ne_top,l,Ne,Ideal.span_singleton_eq_top,support_pt]
  have ex : x.val = a.an (Sp.pt s) y := (back_val s a ne x).symm
  rw [ex,exterior,mem_compl_iff,(a.isOpenEmbedding_an _).injective.mem_set_image,mem_ofPred_eq,
    patch,(reg_patch ha q).mem_unitOpen,Pi.mul_apply]
  exact not_congr ⟨isUnit_of_mul_isUnit_right,fun k => h.mul k⟩

theorem seam_pull [IsProper (family Y).π] [AnalyticMoves]
    {b g h : Y.X.Raw} {u : (family Y).X.Raw}
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    (l : ∀ x, J.stalk x = Ideal.span {slope Y b g h u x})
    {L : Y.X.Line} (ha : ((projY Y).lineMap L).Reg (slope Y b g h u))
    {ι : Type} {D : ι → Y.X.IdealSheafData}
    (units : ∀ z, IsUnit (b z) ↔ ∀ i, z ∉ (D i).support)
    {r : K[X]} (ok : ∀ x, IsUnit (Sp.raw r ((family Y).π x)) →
      (family Y).π.SNCAt x (combined J D))
    {q : K[X]} (nr : ∀ z ∈ U, r.eval₂ s z ≠ 0) (nq : ∀ z ∈ U, q.eval₂ s z ≠ 0)
    (noOne : 1 ∉ U) (cv : Convex ℝ U) {w : ℂ} (hw : w ∈ U) (j : ℤ) :
    Function.Bijective (pullH ℚ (rim (exterior s I a (slope Y b g h u) q)
      (place hw (clock s a))) j) := by
  refine edge s a noOne hw ((family Y).closedImm I) _ (seam I J) cv
    (seam_closed ..) (seam_lift ..) (cut s a noOne l ha nq) ?_ j
  exact fun z hz y hy => moves e l units (ok _ ((unit_at s hy r).mpr (nr z hz)))

#print axioms seam_pull
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
