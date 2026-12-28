module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-! A filtered relative class on a smooth projective pair lifts to the
ordinary filtered holomorphic complex of the pair.  No filtered statement
about the total space of the degenerating pencil is used. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic DiffSpace

set_option maxHeartbeats 2000000
attribute [local implicit_reducible] SnPair.openF
variable {K : Type} [Field K] [Geo.HodgeComparison] {s : K →+* ℂ} {i p : ℤ}
local notation "oF" => SnPair.openF (Sp K)

theorem sn_filtered_hol (A : Cell (SNC K))
    {x : A.snCell.HB (Sp.pt s) ℂ i} {z} (hz : Zig x z)
    (hx : x ∈ A.snCell.F s i p) :
    ∃ y, (A.snCell.cohNat (Holinc s p)).H i y = (A.snCell.cohNat (toHol s)).H i z := by
  obtain ⟨y,hy⟩ := (A.sn_mem_F s i p hz).mp hx
  refine ⟨(A.cohAlong oF (logHolOpen (derivedF p) s)).H i y, Eq.trans ?_ hy⟩
  refine Cx.square_H_apply ?_ y
  rw [cohAlong_post,cohAlong_pre]
  exact congrArg (A.cohAlong oF) (logHolMap_open s (incF p)).symm

theorem of_sn_filtered_hol {A : Cell (SNC K)} {B : Cell (SchFT K)}
    (e : A.snCell ≅ B) {x : B.HB (Sp.pt s) ℂ i} {z} (hz : Zig x z)
    (hx : x ∈ B.F s i p) :
    ∃ y, (B.cohNat (Holinc s p)).H i y = (B.cohNat (toHol s)).H i z := by
  obtain ⟨y,hy⟩ := sn_filtered_hol A (hz.pull e.hom) (pullB_mem_F e.hom hx)
  obtain ⟨a,ha⟩ := (Cx.iso_qiso (pullIso (HolF s p) e) i).surjective y
  refine ⟨a,(Cx.iso_qiso (pullIso (Hol s) e) i).injective ?_⟩
  rw [pullIso_hom,Cx.square_H_apply (cohNat_naturality (Holinc s p) e.hom),
    Cx.square_H_apply (cohNat_naturality (toHol s) e.hom)]
  rw [pullIso_hom] at ha
  rw [ha]
  exact hy

theorem pair_filtered_hol {X D : SchFT K}
    [Smooth X.π] [Smooth D.π] [IsProjective X.π] [IsProjective D.π]
    (f : D ⟶ X) {x : (pair f).HB (Sp.pt s) ℂ i} {z} (hz : Zig x z)
    (hx : x ∈ (pair f).F s i p) :
    ∃ y, ((pair f).cohNat (Holinc s p)).H i y =
      ((pair f).cohNat (toHol s)).H i z :=
  of_sn_filtered_hol (A := pair (SnPair.compactMap f))
    (mapPairIso oF (SnPair.compactMap f)) hz hx

#print axioms pair_filtered_hol
end AbsoluteHodge.Bridge.Disk.Shore.Compact
