module
public import Bridge.ChartDivisor
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 1400000
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())

set_option backward.isDefEq.respectTransparency false

theorem compareImage {A B T : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
    {i : A → T} {j : B → T} (f : IsEmbedding i) (g : IsEmbedding j) (eq : range i = range j) :
    ∃ e : A ≃ₜ B, ∀ x, i x = j (e x) := by
  let a : C(A,T) := ⟨i,f.continuous⟩
  let b : C(B,T) := ⟨j,g.continuous⟩
  let u := (isHomeomorph_subRep a _ f eq).homeomorph
  let v := (isHomeomorph_subRep b _ g rfl).homeomorph
  refine ⟨u.trans v.symm,fun x => ?_⟩
  exact (congrArg Subtype.val (v.apply_symm_apply (u x))).symm

theorem cut_mem (D : Y.X.IdealSheafData) {g : Y.X.Raw}
    (st : ∀ z, D.stalk z = Ideal.span {g z}) (x : Y.ratPt) :
    x ∈ range (Y.closedImm D).pt ↔ x.val.eval g = 0 := by
  have h : (Y.closedImm D).hom.IsHypersurface g :=
    ⟨inferInstance,by rw [ker_closedImm];exact st⟩
  rw [SFT.Hom.mem_range_analytic_pt,closedImm_hom,range_subschemeι]
  have hs := h.mem_support_iff x.val.support
  rw [ker_closedImm,← eval_ne_zero_iff,not_ne_iff] at hs
  exact hs

theorem off_mem (D : Y.X.IdealSheafData) {g : Y.X.Raw}
    (st : ∀ z, D.stalk z = Ideal.span {g z}) (x : Y.ratPt) :
    x ∈ range (Y.openImm D.support.compl).pt ↔ x.val.eval g ≠ 0 := by
  rw [ne_eq,← cut_mem D st x,SFT.Hom.mem_range_analytic_pt,SFT.Hom.mem_range_analytic_pt,
    (truePair_closedImm Y D).range]
  rfl

#print axioms compareImage
#print axioms cut_mem
#print axioms off_mem
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
