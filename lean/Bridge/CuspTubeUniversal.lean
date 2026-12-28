module
public import Bridge.CuspTubeActual
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! A single ambient cutoff works for every compactly supported form,
even when the compact sets grow to the entire open variety. Only the
domain of the tube changes. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory ProjectiveLine Set Topology Filter
open OAI.NumberTheory.Transcendence Geo Analytic Form Betti
open Disk.Shore.Compact
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 3200000
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {A : Type} [CommRing A] (F : Fiber A)

abbrev infinity : Set (F.total.pt F.s) :=
  F.total.anSet F.s (chart F.X.X 0 : Set _)ᶜ

structure Mask where
  θ : Form (F.total.pt F.s)
  U : Set (F.total.pt F.s)
  S : Set (F.total.pt F.s)
  dt : θ.HasDeg 0
  op : IsOpen U
  sop : IsOpen S
  zero : range (F.atZero.an F.s) ⊆ U
  pole : F.infinity ⊆ S
  inside : S ⊆ U
  locally_constant : ∀ x ∈ U, (d θ).ZeroAt x
  vanish : ∀ x ∈ S, θ.ZeroAt x
  section_one : pullGlobal (F.atZero.an F.s) (smoothAtAn _ F.atZero) θ = 1

theorem mask_exists : Nonempty (Mask F) := by
  have : Smooth F.total.π := (snc F.M).smooth
  have : IsProjective F.X.π := F.M.projective
  have : IsProjective F.total.π := projective F.M
  have : CompactSpace (F.X.pt F.s) := F.X.π.compactSpace_an F.s
  have cl : IsClosed F.infinity := SFT.isClosed_anSet F.s (chart F.X.X 0).isOpen.isClosed_compl
  have dis : Disjoint (F.atZero.an F.s '' univ) F.infinity := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,_,rfl⟩ hz
    change (F.atZero.an F.s z).val.support ∉ chart F.X.X 0 at hz
    rw [F.with_zero] at hz
    exact hz (support_mkPt ..)
  have su : (1 : Form (F.X.pt F.s)).SupportedIn univ :=
    fun x hx => False.elim (hx (mem_univ x))
  obtain ⟨θ,U,S,dt,op,sop,zu,ps,ins,dc,vs,e⟩ :=
    cutoff_tube (smoothAtAn F.s F.atZero) (smoothAtAn F.s F.down) F.down_zero
      isCompact_univ su d_one cl dis
  rw [map_one,mul_one] at dc e
  exact ⟨⟨θ,U,S,dt,op,sop,zu,ps,ins,dc,vs,e⟩⟩

theorem away_or_pole (z : F.aside) : z.val ∈ F.infinity ∨ F.down.an F.s z.val ∈ F.bdry := by
  refine or_iff_not_imp_left.mpr fun hz => ?_
  change (F.down.an F.s z.val).val.support ∉ F.U
  intro h
  apply z.property
  refine ⟨?_,not_not.mp hz⟩
  change (ProjectiveLine.π F.X.X) z.val.val.support ∈ F.U
  change ((ProjectiveLine.π F.X.X).pt z.val.val).support ∈ F.U at h
  rwa [Scheme.pt.support_pt] at h

namespace Mask
variable {F} (M : Mask F)
local notation "p₀" => F.down.an F.s
local notation "s₀" => F.atZero.an F.s
variable {a : Form (F.X.pt F.s)} {k : Set (F.X.pt F.s)}

theorem on_section (a : Form (F.X.pt F.s)) :
    pullGlobal s₀ (smoothAtAn _ F.atZero) (F.spread M.θ a) = a := by
  rw [spread,map_mul,M.section_one,one_mul]
  exact (pull_global_comp (smoothAtAn _ F.atZero) (smoothAtAn _ F.down)
    (fun _ => regAt_id) F.down_zero a).trans (Form.pull_id _)

theorem zero_away (ha : a.SupportedIn k) {y} (hy : p₀ y ∉ k) :
    (F.spread M.θ a).ZeroAt y := by
  have e := pull_global_zero (smoothAtAn _ F.down) (y := y) (ha _ hy)
  simpa only [spread,ZeroAt,mul_zero] using (EqAt.refl M.θ y).mul e

theorem closed_on [T2Space (F.X.pt F.s)]
    (hc : IsCompact k) (ha : a.SupportedIn k) (ca : d a = 0)
    (y) (hy : y ∈ M.U ∪ (p₀) ⁻¹' kᶜ) : (d (F.spread M.θ a)).ZeroAt y := by
  rcases hy with hu|hv
  · have e : d (pullGlobal p₀ (smoothAtAn _ F.down) a) = 0 :=
      (show d (pullGlobal p₀ (smoothAtAn _ F.down) a) =
        pullGlobal p₀ (smoothAtAn _ F.down) (d a) from d_pull a).trans (by rw [ca,map_zero])
    rw [spread,d_mul,e,mul_zero,add_zero]
    simpa only [ZeroAt,zero_mul] using (M.locally_constant y hu).mul
      (EqAt.refl (pullGlobal p₀ (smoothAtAn _ F.down) a) y)
  · have q : ∀ᶠ z in 𝓝 y, (F.spread M.θ a).ZeroAt z := by
      filter_upwards [(hc.isClosed.isOpen_compl.preimage (p₀).continuous).eventually_mem hv]
        with z hz
      exact M.zero_away ha hz
    simpa only [map_zero] using eqAt_d q trivial trivial

theorem tube (hc : IsCompact k) (dis : Disjoint k F.bdry)
    (ha : a.SupportedIn k) (ca : d a = 0) :
    ∃ T : Tube F, IsOpen T.side ∧ (∀ z ∈ T.U, (d (F.spread M.θ a)).ZeroAt z) ∧
      ∀ z : T.side, (F.spread M.θ a).ZeroAt z.val.val := by
  have : IsProjective F.X.π := F.M.projective
  let V := (p₀) ⁻¹' kᶜ
  have vo : IsOpen V := hc.isClosed.isOpen_compl.preimage (p₀).continuous
  have side (z : F.aside) : z.val ∈ M.S ∪ V :=
    (F.away_or_pole z).imp (fun h => M.pole h) (fun h h' => disjoint_left.mp dis h' h)
  have sub : F.special ⊆ M.U ∪ V := by
    intro z hz
    rcases F.corner.cover z hz with e|e
    · exact (side ⟨z,e⟩).imp_left (fun h => M.inside h)
    · exact .inl (M.zero e)
  let T : Tube F := ⟨M.U ∪ V,M.op.union vo,sub,(subVal (M.U ∪ V)) ⁻¹' (M.S ∪ V),side⟩
  refine ⟨T,(M.sop.union vo).preimage (subVal _).continuous,M.closed_on hc ha ca,?_⟩
  intro z
  have h : z.val.val ∈ M.S ∪ V := z.property
  rcases h with e|e
  · simpa only [spread,ZeroAt,zero_mul] using (M.vanish _ e).mul
      (EqAt.refl (pullGlobal p₀ (smoothAtAn _ F.down) a) z.val.val)
  · exact M.zero_away ha e

end Mask

#print axioms mask_exists
#print axioms Mask.tube
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
