module
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Tags

/-! Split the two axes of a repeated register into tags, without
changing the point on the panel or any site radius. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates
open Schanuel Schanuel.Presentation VolumeComparison TensorArrays Matrix Filter Topology
open scoped Classical

variable {K : Type} [Field K] {X : Reg ℕ}
  (r : Rig K X) (a : PrescribedBranch K) (w : Board ℕ) (i : ℕ)
  (E : Type) [Fintype E]

local notation "C" => r.columns a w i E
local notation "D" => r.narrow a w i E
local notation "e" => r.joinE a w i E

@[implicit_reducible] def splitStamp (s : (C).Ink) : (D).Ink where
  portLayout := s.portLayout
  ink x y := s.ink x.1 (x.2.1,x.2.2,y)
  loc x := by
    intro z y y' h
    apply s.loc x.1
    change ((r.cable a w).layout tick i).rel z _ _
    simp only [Rig.cable,Cable.layout,Tensor.Layout.rel_prod]
    exact ⟨by simp,by simp,h⟩
  inj := by
    intro x y h
    apply (e).injective
    exact s.inj (a₁ := e x) (a₂ := e y) h

private lemma stack_pulse {I : Type} [Fintype I] {Y : I → Type}
    [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [∀ j, DecidableEq (Y j)]
    (net : ∀ j, Tensor.Layout ℝ (Y j))
    (s : Stamp (fun j => (Gen.pulse (net j)).portLayout))
    (j : I) (x : Y j) (p : s.portLayout.port) :
    (s.stack (fun j => Gen.pulse (net j))).mat ⟨j,x⟩ p =
      if s.ink j x = p then 1 else 0 := by
  by_cases h : p ∈ Set.range (s.ink j)
  · obtain ⟨y,rfl⟩ := h
    rw [Stamp.stack_ink, (s.injective j).eq_iff]
    change (1 : Matrix (Y j) (Y j) ℂ) x y = _; rw [Matrix.one_apply]; congr!
  rw [Stamp.stack_zero _ _ _ _ h, ite_eq_right (fun h' => h ⟨_,h'⟩)]

set_option maxHeartbeats 900000 in
theorem split_panel (s : (C).Ink) {Y : Type} (A : Matrix Y (C).Var ℂ) (ha : Surj A) :
    (D).panel (splitStamp r a w i E s) (A.submatrix id e) (Clay.surj_recols ha _) =
      (C).panel s A ha := by
  apply Clay.gen_eq
  ext y p
  erw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨x,l,j⟩,b⟩
  refine congrArg (A y (e ⟨(x,l,j),b⟩) * ·) ?_
  exact (stack_pulse (fun _ : (D).I => r.G.layout tick i)
    (splitStamp r a w i E s) (x,l,j) b p).trans
    (stack_pulse (fun _ : (C).I => (r.cable a w).layout tick i) s x (l,j,b) p).symm

lemma stamp_rad (c : Clay) {B : ℝ} (hb : 0 ≤ B) (h : ∀ x, (c.ms x).rad ≤ B) :
    c.std.portLayout.rad ≤ B := by
  rw [PortLayout.rad_le_iff, Stamp.std_sites]
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  · rwa [abs_zero]
  obtain ⟨x,hx⟩ := (PortLayout.mem_tagSites ..).mp hy
  exact ((c.ms x).le_rad hx).trans (h x)

end AbsoluteHodge.Bridge.K1
