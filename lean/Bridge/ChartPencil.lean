module
public import Bridge.ChartAffine
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

variable [Connectivity] [Smooth Y.π] [PreirreducibleSpace Y.X]
    {n : ℕ} (dim : ∀ x, Y.π.rdim x = n)
    (R : Perturbation ι Y) (hr : Y.Renders R.h)
    {T : Type} [TopologicalSpace T] {F : T → (ι → ℂ) × ℂ}
    {good : Set ((ι → ℂ) × ℂ)} {d : MvPolynomial ι ℂ}
    (tube : Tube good {s | MvPolynomial.eval s d ≠ 0})
    (bad : ∀ s (x : Y.ratPt), Y.π.Critical x.val (R.fiber s) → (s,value R s x) ∉ good)
include dim hr tube bad

theorem pencil (s : (V).ratPt) (sd : MvPolynomial.eval (Params.coord s) d ≠ 0)
    (sm : Y.SimpleMorse (R.fiber (Params.coord s)))
    (j : Y.ratPt → PB F (Params.coord s)) (em : IsOpenEmbedding j)
    (eq : ∀ x, proj F (Params.coord s) (j x) = value R (Params.coord s) x)
    (edge : ∀ x, x ∉ range j → CanMove (proj F (Params.coord s)) ∅ x) :
    ∃ N, IsPencil n F good (Params.coord s) N := by
  let C : Set Y.ratPt := {x | Y.π.Critical x.val (R.fiber (Params.coord s))}
  refine ⟨j '' C,tube.cofinite _ sd,?_,?_,?_,?_,?_⟩
  · intro p hp
    by_cases h : p ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact move_from em eq x (move_of_not_critical x (Y.π.smoothAt _)
        (R.reg_fiber (Params.coord s) _ trivial) (fun c => hp ⟨x,c,rfl⟩))
    · exact edge p h
  · rintro _ ⟨x,hx,rfl⟩
    exact morse_from em eq x (morseAt x (Y.π.smoothAt _) (dim _)
      (R.reg_fiber (Params.coord s) _ trivial) (sm.morse x hx))
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq]
    exact bad _ x hx
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [eq,eq] at e
    exact congrArg j (sm.inj x y hx hy e)
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [eq,eq]
    exact bypass R hr tube bad s sd x y hx hy

#print axioms pencil
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
