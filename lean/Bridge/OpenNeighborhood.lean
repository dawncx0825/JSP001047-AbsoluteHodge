module
public import Bridge.OpenAxis
public import Bridge.CuspTubeForms

/-! Primitive equations in the ambient space, valid in a neighborhood
of each corresponding stratum. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic
variable {Y ι : Type} [TopologicalSpace Y] [Plots Y] [LinearOrder ι]

def defect (γ : Cube ι → Form Y) (a : Cube ι) : Form Y :=
  (∑ i ∈ a.unop, Cube.sign a i • γ (Cube.erase a i)) + Cx.sign a.unop.card • Form.d (γ a)

structure Neighborhood (B : ι → Set Y) (n : ℤ) (k : ℕ) (α : Form Y)
    (γ : Cube ι → Form Y) : Prop where
  deg : ∀ a, (γ a).HasDeg (n - (a.unop.card:ℤ) - 1)
  origin : Form.d (γ Cube.empty) = α
  rel : ∀ a, a.unop.Nonempty → a.unop.card < k →
    ∀ᶠ y in 𝓝ˢ {z | ∀ i ∈ a.unop, z ∈ B i}, (defect γ a).ZeroAt y

theorem defect_pull {Z : Type} [TopologicalSpace Z] [Plots Z]
    {f : C(Z,Y)} (hf : ∀ z, SmoothAt f z) (γ : Cube ι → Form Y) (a : Cube ι) :
    Form.pullGlobal f hf (defect γ a) = defect (fun i => Form.pullGlobal f hf (γ i)) a := by
  unfold defect
  have eq : Form.d (Form.pullGlobal f hf (γ a)) = Form.pullGlobal f hf (Form.d (γ a)) := Form.d_pull _
  simp only [map_add,map_sum,map_zsmul,eq]

#print axioms defect_pull
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
