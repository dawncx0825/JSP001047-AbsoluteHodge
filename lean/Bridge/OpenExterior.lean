module
public import Bridge.OpenAmbient
public import Bridge.OpenCompress
public import Bridge.OpenMatch
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! Uniform ambient equations for a primitive over an SNC boundary.
No smoothness is required for the union of its components. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic Form Betti
set_option maxHeartbeats 1900000
variable {ι : Type} [LinearOrder ι] [Fintype ι] {S : Scheme.{0}} {X : Cube ι ⥤ SFT S}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π) (s : S.pt ℂ)
set_option quotPrecheck false
local notation "A" => (X.obj Cube.empty).pt s
local notation "B₀" => components (X := X.obj Cube.empty) s D

include h hs hp
theorem extend_equations {B : Set (A)} (sub : ∀ i, (B₀) i ⊆ B)
    {n : ℤ} {k : ℕ} {x : subH ℂ B n} {α : Form (A)} (m : OpenMatch x α)
    {γ : FaceForms X s} (e : Equations X s n k α γ) :
    ∃ η, Neighborhood (B₀) n k α η := by
  obtain ⟨_,V,op,sv,_,_,z,_⟩ := m
  obtain ⟨f,hf,ef⟩ := press_cube h hs hp s op (fun i => (sub i).trans sv)
  choose u du eu using fun a => extend_leg h hs hp s a (γ a) (e.deg a)
  refine ⟨fun a => pullGlobal hf.map hf.sm (u a),
    fun a => pull_global_deg (f := hf.map) hf.sm (du a),?_,?_⟩
  · have g := eu Cube.empty
    rw [leg_empty] at g
    exact (Form.d_pull _).trans ((congrArg (pullGlobal hf.map hf.sm)
      ((congrArg Form.d g).trans e.origin)).trans (hf.fixes z))
  · intro a ha hk
    have sz : {w | ∀ i ∈ a.unop, w ∈ (B₀) i} = range (leg X s a) :=
      Set.ext fun w => (in_leg h s a w).symm
    have cl := h.closed (Cube.stop a)
    have sa := h.smooth hs a
    have sx := hs.smooth
    have emb : HolEmbedding (leg X s a) :=
      (X.map (Cube.stop a)).hom.holEmbedding_an (X.map (Cube.stop a)).over
    have eq : restrictLeg s X a (defect u a) = 0 :=
      (restrict_defect eu a).trans (e.rel a ha hk)
    rw [sz,← defect_pull (f := hf.map) hf.sm u a]
    exact pull_zero_near_range emb (g := hf.map) hf.sm eq (ef a)

#print axioms extend_equations
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
