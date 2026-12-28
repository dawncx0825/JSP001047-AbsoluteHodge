module
public import Bridge.OpenLift
public import Bridge.CuspSNCDisappear

/-! Analytic adapted charts from the actual algebraic strict normal
crossings divisor and vanishing of the individual face restrictions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic Form
open Compact.Axis
set_option maxHeartbeats 1850000
variable {ι : Type} {S : Scheme.{0}} {s : S.pt ℂ}

theorem adapted_of_snc {Y : SFT S} {D : ι → Y.X.IdealSheafData}
    [CManifold (Y.pt s)] (hs : Y.π.SNC D) (P : LogPole (Y.pt s)) (γ : Form (Y.pt s))
    (pole : ∀ p, P.r p = 0 → ∃ i, p.val.support ∈ (D i).support)
    (van : ∀ i, TangentZero γ (Y.anSet s (D i).support)) (x : Y.pt s) :
    ∃ (I : Type) (_ : Fintype I) (n : ℕ) (e : Chart (Y.pt s) (Block I n)),
      x ∈ e.source ∧ Adapted P γ e := by
  classical
  have := hs.finite
  let I := Scheme.Hom.active x.val.support D
  let := Fintype.ofFinite I
  obtain ⟨n,e,hx,he⟩ := (hs.sncAt x.val.support).exists_anChart (x := x)
  refine ⟨I,inferInstance,n,e,hx,?_,?_⟩
  · intro p hp z
    obtain ⟨i,hi⟩ := pole p z
    obtain ⟨a,b⟩ := (he p hp i).mp hi
    exact ⟨⟨i,a⟩,b⟩
  · intro i m q a hq Q
    apply van i.val q a hq
    filter_upwards [Q] with b hb
    exact (he (q b) hb.1 i.val).mpr ⟨i.property,hb.2⟩

variable [LinearOrder ι] {X : Cube ι ⥤ SFT S}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    [CManifold ((X.obj Cube.empty).pt s)]
    (P : LogPole ((X.obj Cube.empty).pt s)) (γ : Form ((X.obj Cube.empty).pt s))
include h hs

theorem tangent_of_axis (i : ι) (v : Compact.Axis.along X s Cube.empty i γ = 0) :
    TangentZero γ ((X.obj Cube.empty).anSet s (D i).support) := by
  have si := h.smooth hs (Compact.Axis.more Cube.empty i)
  have ci := h.closed (Compact.Axis.step Cube.empty i)
  have he : HolEmbedding (Compact.Axis.edge X s Cube.empty i) :=
    (X.map (Compact.Axis.step Cube.empty i)).hom.holEmbedding_an (X.map (Compact.Axis.step Cube.empty i)).over
  have eq : (X.obj Cube.empty).anSet s (D i).support = range (Compact.Axis.edge X s Cube.empty i) := by
    ext y
    rw [Compact.Axis.in_edge h,Compact.Axis.leg,show Cube.stop (Cube.empty : Cube ι) = 𝟙 _ from Subsingleton.elim ..,
      X.map_id,SFT.id_an]
    rfl
  rw [eq]
  intro m q x hq hx
  exact tangent_of_pull γ he v q x hq hx

theorem adapted_of_axes
    (pole : ∀ p, P.r p = 0 → ∃ i, p.val.support ∈ (D i).support)
    (van : ∀ i, Compact.Axis.along X s Cube.empty i γ = 0) (x : (X.obj Cube.empty).pt s) :
    ∃ (I : Type) (_ : Fintype I) (n : ℕ)
      (e : Chart ((X.obj Cube.empty).pt s) (Block I n)), x ∈ e.source ∧ Adapted P γ e :=
  adapted_of_snc hs P γ pole (fun i => tangent_of_axis h hs γ i (van i)) x

#print axioms adapted_of_snc
#print axioms tangent_of_axis
#print axioms adapted_of_axes
end AbsoluteHodge.Bridge.Disk.Shore.SNC
