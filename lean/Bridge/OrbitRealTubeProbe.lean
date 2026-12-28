module
public import Bridge.OrbitRealTubeCover

/-! The punctured part of the chart is the actual pullback of the
ordinary family, as a space over the parameter disk. -/
@[expose] public noncomputable section
set_option maxHeartbeats 660000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Betti.Support Set Topology

variable {X Z P : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace P]
    (G : VanPacket X P) (d : C(X,Z)) (e : IsEmbedding (fun x => (d x,G.f x)))

include e in
theorem isolate (a : G.good) (t : ℂ) :
    IsEmbedding (fun y : G.Y a => (d y.val,t)) := by
  let k : Z × ℂ → Z × P := fun x => (x.1,a.val)
  have ck : Continuous k := continuous_fst.prodMk continuous_const
  refine IsEmbedding.of_comp ((d.continuous.comp continuous_subtype_val).prodMk continuous_const)
    ck ?_
  rw [show k ∘ (fun y : G.Y a => (d y.val,t)) =
      (fun x => (d x,G.f x)) ∘ Subtype.val from funext fun y =>
      Prod.ext rfl (show G.f y.val = a.val from y.property).symm]
  exact e.comp .subtypeVal

include e in
theorem packet_emb {U : Set ℂ} (g : C(U,G.good)) :
    IsEmbedding (fun y : G.probe g => (d y.val.1,y.val.2.val)) := by
  let k : Z × U → (Z × P) × U := fun x => ((x.1,(g x.2).val),x.2)
  have ck : Continuous k := (continuous_fst.prodMk
    (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).prodMk continuous_snd
  have emb : IsEmbedding (fun y : G.probe g => (d y.val.1,y.val.2)) := by
    refine IsEmbedding.of_comp ((d.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd) ck ?_
    rw [show k ∘ (fun y : G.probe g => (d y.val.1,y.val.2)) =
        Prod.map (fun x => (d x,G.f x)) id ∘ Subtype.val from funext fun y =>
        Prod.ext (Prod.ext rfl y.property.symm) rfl]
    exact (e.prodMap .id).comp .subtypeVal
  exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp emb

end AbsoluteHodge.Bridge.Disk.Nearby

namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti Betti.Support Nearby

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    {c : Bubble σ} [Analytic.Connectivity] [AnalyticMoves]
    {X : Type} [TopologicalSpace X] {p : X → ℂ} {ρ : X → F.X.pt ratCx} {E : Set X}
    {T U : Set ℂ} (h : Track p ρ E (locus A c) (fixedSet A) T)
include h

theorem single {w : ℂ} (hw : w ∈ T) (ok : w ∈ c.safe D.good) :
    Nearby.Slice (Nearby.fiber p w) (coords p ρ)
      (fun y : D.family.Y (D.pick ok) => (D.family.p.an ratCx y.val,w)) := by
  refine h.slice (singleton_subset_iff.mpr hw)
    (isolate D.family.packet _ D.family_embedding (D.pick ok) w)
    (fun y => ⟨D.hit ok y,rfl⟩) ?_
  rintro _ (rfl : _ = w) b hb
  obtain ⟨y,hy⟩ := D.cover ok _ hb
  exact ⟨y,Prod.ext hy rfl⟩

theorem full {w : ℂ} (hw : w ∈ U) (i : U ⊆ T) (cv : Convex ℝ U)
    (ok : U ⊆ c.safe D.good) (j : ℤ) :
    Function.Bijective (pullH ℚ (Support.inc (place hw p)) j) := by
  let g : C(U,D.family.packet.good) := (c.map D.good).comp (Support.inc ok)
  let u : U := ⟨w,hw⟩
  have s : Nearby.Slice (p ⁻¹' U) (coords p ρ)
      (fun y : D.family.packet.probe g =>
        (D.family.p.an ratCx y.val.1,y.val.2.val)) := by
    refine h.slice i (packet_emb D.family.packet _ D.family_embedding g) (fun y =>
      ⟨D.hit (ok y.val.2.property) ⟨y.val.1,y.property⟩,y.val.2.property⟩) ?_
    intro z hz x hx
    obtain ⟨y,hy⟩ := D.cover (ok hz) x hx
    exact ⟨⟨(y.val,⟨z,hz⟩),y.property⟩,Prod.ext hy rfl⟩
  exact s.compare (D.single h (i hw) (ok hw)) _ (D.family.packet.atFiber g u rfl)
    (fun _ => rfl) j (cap_pull D.family.packet cv g u j)

theorem low (wl : WeakLefschetz.Compact) {w : ℂ} (hw : w ∈ T)
    (ok : w ∈ c.safe D.good) {i : ℤ} (lt : i < F.r) :
    Subsingleton (piece E (Nearby.fiber p w) i) := by
  refine (D.single h hw ok).low ?_ i (ordinary_low D wl (D.pick ok) lt)
  intro x y eq
  have px : p x.val = w := x.property
  have ry : ρ x.val = D.family.p.an ratCx y.val := congrArg Prod.fst eq
  rw [h.cut _ (px.symm ▸ hw),ry]
  have k := D.hit ok y
  have e : (D.family.p.an ratCx y.val).val.support ∉ F.U ↔
      y ∈ base D.family (D.pick ok) := by
    change (D.family.p.hom.pt y.val.val).support ∉ F.U ↔ _
    rw [Scheme.pt.support_pt]
    exact (not_congr (D.family.mem_locus F.U y.val)).symm
  exact ⟨fun a => e.mp a.1,fun a => ⟨e.mpr a,(fixed_iff A ok.1 (e.mpr a)).mp k⟩⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
