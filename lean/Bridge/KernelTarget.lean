module
public import Bridge.KernelTunnel
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 1100000
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix Topology Scheme.pt Polynomial Puiseux

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "s₀" => A.H.a.toRingHom
local notation "I₀" => A.sweep.I
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

theorem endLift {x : (C₀).W.Pt} (hx : (C₀).baseHom.pt x = (H₀).a)
    {t : ℂ} (ht : (x (C₀).w)^(Q₀).r = t) :
    ∃ k : C(placeIn A t,(Q₀).main.pt ((C₀).W.seat x)), ∀ y,
      (send A).pt y.val = A.through.pt (k y).val := by
  have eq : (Sp.map (Q₀).k.ψ ≫ Sp.map (travel A.sweep.F A.sweep.C)).pt ((C₀).W.seat x) =
      atTime (s₀) t := by
    rw [← ht,atTime,← (Q₀).clock_read x hx,← Sp.map_comp,Sp.map_pt]
    change Sp.pt ((Sp.pt x.toRingHom).toRingHom.comp _) = _
    rw [Sp.toRingHom_pt]
  let e := (Q₀).toFamily.pb.anHomeomorph eq
  let f : placeIn A t → (Q₀).host.pt ((C₀).W.seat x) := fun y => e.symm ⟨y.val,y.property.2⟩
  have cf : Continuous f := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have ef (y : placeIn A t) : (Q₀).toFamily.hom.pt (f y).val = y.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨y.val,y.property.2⟩)
  have cl := (Q₀).closed
  have hit (y : placeIn A t) : f y ∈ range ((Q₀).arrow.an ((C₀).W.seat x)) := by
    rw [SFT.Hom.range_an,SFT.mem_anSet]
    have im := (Q₀).arrow.hom.support_ker
    rw [(Q₀).arrow.hom.isClosedMap.isClosed_range.closure_eq,(Q₀).ideal] at im
    rw [← im]
    change (f y).val.support ∈ ((I₀).comap (Q₀).toFamily.hom).support
    rw [support_comap]
    change (Q₀).toFamily.hom (f y).val.support ∈ (I₀).support
    rw [← support_pt,ef]
    exact y.property.1
  choose k hk using hit
  have ck : Continuous k := ((Q₀).arrow.isEmbedding_an _).continuous_iff.mpr
    (cf.congr fun y => (hk y).symm)
  refine ⟨⟨k,ck⟩,fun y => ?_⟩
  have he : (Q₀).arrow.hom.pt (k y).val = (f y).val := congrArg Subtype.val (hk y)
  change (send A).pt y.val = A.through.pt (k y).val
  rw [send,pt_comp,PencilModel.through,pt_comp,he,PencilModel.back,pt_comp,
    Ramified.toAmbient,pt_comp,ef]

#print axioms endLift
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
