module
public import Bridge.ChartLink
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {n : ℕ}
    {j : U → T} {f : T → ℂ} {g : U → ℂ}
    (em : IsOpenEmbedding j) (eq : ∀ t, f (j t) = g t) (x : U)

include em eq

theorem move_from (h : CanMove g ∅ x) : CanMove f ∅ (j x) := by
  let : Nonempty U := ⟨x⟩
  let e := em.toOpenPartialHomeomorph j
  have hx : x ∈ e.source := trivial
  have h' : CanMove g ∅ (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  refine CanMove.of_chart e.symm (e.map_source hx) h' ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with t ht
  exact ⟨(eq _).symm.trans (congrArg f (e.right_inv ht)),Iff.rfl⟩

theorem morse_from (h : MorseAt n g x) : MorseAt n f (j x) := by
  let : Nonempty U := ⟨x⟩
  let e := em.toOpenPartialHomeomorph j
  have hx : x ∈ e.source := trivial
  obtain ⟨a,ha,hz,hd⟩ := h
  have he : e.symm (j x) = x := e.left_inv hx
  refine ⟨e.symm.trans a,⟨e.map_source hx,show e.symm (j x) ∈ a.source by rwa [he]⟩,(congrArg a he).trans hz,fun y hy => ?_⟩
  calc
    f y = f (j (e.symm y)) := congrArg f (e.right_inv hy.1).symm
    _ = _ := by rw [eq,hd (e.symm y) hy.2,eq];rfl

#print axioms move_from
#print axioms morse_from
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
