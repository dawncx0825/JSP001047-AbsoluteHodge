module
public import Bridge.OffDescend
public import Bridge.OpenTower
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

/-! Transport every face simultaneously. Naturality for the erasing
inclusions intertwines the signed sums, including the first relation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Filter Topology Set Opposite
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods Geo Form
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore.Compact
set_option maxHeartbeats 1900000
namespace Reading
open SFT
variable {S T : Scheme.{0}} {u : T ⟶ S} {s : S.pt ℂ} {t : T.pt ℂ}
    {D X : SFT S} {D' X' : SFT T}
    {b : D ⟶ X} {b' : D' ⟶ X'}
    {cd : Cart u D' D} {cx : Cart u X' X}

def inversePull (cx : Cart u X' X) (e : u.pt t = s) :=
  pullGlobal (returnMap cx e) (fun z => (return_hol cx e z).smoothAt)

theorem inversePull_d (cx : Cart u X' X) (e : u.pt t = s) (α : Form (X'.pt t)) :
    d (inversePull cx e α) = inversePull cx e (d α) := d_pull α

theorem inversePull_comm (hc : cd.Comm cx b' b) (e : u.pt t = s) (γ : Form (X'.pt t)) :
    pullGlobal (b.an s) (smoothAtAn s b) (inversePull cx e γ) =
      inversePull cd e (pullGlobal (b'.an t) (smoothAtAn t b') γ) := by
  have r (z) : SmoothAt (returnMap cd e) z := (return_hol cd e z).smoothAt
  have sm (z) : SmoothAt ((b'.an t).comp (returnMap cd e)) z :=
    (smoothAtAn t b' _).comp (r z)
  unfold inversePull
  rw [pull_global_comp _ _ sm (return_comm hc e),← pull_global_comp r (smoothAtAn t b') sm rfl]

open Axis
variable {ι : Type} [LinearOrder ι]
    {Y : Cube ι ⥤ SFT S} {Y' : Cube ι ⥤ SFT T}
    (c : CartNat u Y' Y) (e : u.pt t = s)

def inverseFaces (γ : FaceForms Y' t) : FaceForms Y s :=
  fun a => inversePull (c.app a) e (γ a)

theorem faces_inverse (γ : FaceForms Y' t) (a : Cube ι) :
    faces Y s (inverseFaces c e γ) a = inversePull (c.app a) e (faces Y' t γ a) := by
  unfold faces
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  exact congrArg (fun z : Form ((Y.obj a).pt s) => Cube.sign a i • z)
    (inversePull_comm (c.comm (Cube.face (Cube.erase_subset a i))) e (γ (Cube.erase a i)))

theorem inverse_equations {n : ℤ} {k : ℕ}
    {α : Form ((Y'.obj Cube.empty).pt t)} {γ : FaceForms Y' t}
    (eqs : Equations Y' t n k α γ) :
    Equations Y s n k (inversePull (c.app Cube.empty) e α) (inverseFaces c e γ) := by
  refine ⟨fun a => pull_global_deg _ (eqs.deg a),?_,?_⟩
  · unfold inverseFaces
    rw [inversePull_d,eqs.origin]
  · intro a ne lt
    rw [faces_inverse]
    have h := congrArg (inversePull (c.app a) e) (eqs.rel a ne lt)
    rw [map_add,map_zsmul,map_zero,← inversePull_d] at h
    exact h

#print axioms inverse_equations
end Reading

namespace Pencil
open Reading
variable {W : Hall} (M : AffineCompactification W.A) (y : W.Mark)
set_option quotPrecheck false
local notation "q₀" => (W.loc y).toRingHom
local notation "t₀" => Sp.pt (RingHom.id ℂ)

open Groups Betti Cell
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
theorem descend_equations {n : ℤ} {k : ℕ}
    {α : Form ((M.bar.baseChange (Sp.map q₀)).pt t₀)}
    {γ : Axis.FaceForms (M.baseChange q₀).cube t₀}
    (eqs : Axis.Equations (M.baseChange q₀).cube t₀ n k α γ) :
    ∃ γ', Axis.Equations M.cube (overMark M y).s n k (descend M y α) γ' := by
  have h := inverse_equations (M.cubeCart q₀) (afterPt q₀) eqs
  rw [M.cubeCart_empty] at h
  exact ⟨_,h⟩

#print axioms descend_equations
end Pencil
end AbsoluteHodge.Bridge.Affine
