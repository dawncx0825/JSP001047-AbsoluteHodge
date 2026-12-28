module
public import Bridge.ChartTube
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open Disk.Arc
variable [Connectivity] [Smooth Y.π] [PreirreducibleSpace Y.X]
    {n : ℕ} (dim : ∀ x, Y.π.rdim x = n)
    (R : Perturbation ι Y) (hr : Y.Renders R.h)
    {T : Type} [TopologicalSpace T] {F : T → Space ι}
    {good : Set (Space ι)} {D : Space ι} (cut : Through D good)
    (bad : ∀ s (x : Y.ratPt), Y.π.Critical x.val (R.fiber s) → (s,value R s x) ∉ good)
include dim hr cut bad

theorem choose {P : (ι → ℂ) → Prop}
    {q : MvPolynomial ι ℂ} (ne : q ≠ 0)
    (atInfinity : ∀ v, MvPolynomial.eval v q ≠ 0 → P v ∧
      ∃ j : Y.ratPt → PB F v, IsOpenEmbedding j ∧
        (∀ x, proj F v (j x) = value R v x) ∧
        ∀ x, x ∉ range j → CanMove (proj F v) ∅ x) :
    ∃ v N, P v ∧ IsPencil n F good v N := by
  obtain ⟨d,hd,tube⟩ := through_tube cut
  obtain ⟨Ω,hΩ,h⟩ := R.simple_morse hr (by norm_num)
  have : Nonempty (V).X := inferInstanceAs (Nonempty (PrimeSpectrum _))
  obtain ⟨s,hs,e⟩ := Params.exists_ratPt_mem_avoid hΩ.nonempty (mul_ne_zero hd ne)
  rw [map_mul] at e
  obtain ⟨u,j,em,eq,edge⟩ := atInfinity _ (right_ne_zero_of_mul e)
  obtain ⟨N,pl⟩ := pencil dim R hr tube bad s (left_ne_zero_of_mul e) (h s hs) j em eq edge
  exact ⟨_,N,u,pl⟩

#print axioms choose
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
