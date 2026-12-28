module
public import Bridge.OpenTower
public import Bridge.OpenLift
public import Bridge.OpenNeighborhood

/-! Homogeneous extensions from an arbitrary face and the pullback of
their ambient alternating sum. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic Geo Form
set_option maxHeartbeats 1900000
variable {ι : Type} [LinearOrder ι] {S : Scheme.{0}} {X : Cube ι ⥤ SFT S}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π) (s : S.pt ℂ)
set_option quotPrecheck false
local notation "A" => (X.obj Cube.empty).pt s

def restrictLeg (X : Cube ι ⥤ SFT S) (a : Cube ι) :=
  pullGlobal (leg X s a) (smoothAtAn s (X.map (Cube.stop a)))

theorem leg_empty (x : Form (A)) : restrictLeg s X Cube.empty x = x := by
  have e : leg X s Cube.empty = ContinuousMap.id _ := by
    rw [leg,show Cube.stop (Cube.empty : Cube ι) = 𝟙 _ from Subsingleton.elim ..,
      X.map_id,SFT.id_an]
  have aux (f : C((A),(A))) (hf : ∀ z, SmoothAt f z) (ef : f = .id _) :
      pullGlobal f hf x = x := by subst f; exact Form.pull_id _
  exact aux _ (smoothAtAn s (X.map (Cube.stop Cube.empty))) e

theorem leg_comp {a b : Cube ι} (g : a ⟶ b) (x : Form (A)) :
    pullGlobal ((X.map g).an s) (smoothAtAn s _) (restrictLeg s X b x) =
      restrictLeg s X a x := by
  refine pull_global_comp (f := (X.map g).an s) (g := leg X s b) (h := leg X s a)
    (smoothAtAn s (X.map g)) (smoothAtAn s (X.map (Cube.stop b))) (smoothAtAn s (X.map (Cube.stop a))) ?_ x
  rw [leg,leg,← SFT.comp_an,← X.map_comp,
    show g ≫ Cube.stop b = Cube.stop a from Subsingleton.elim ..]

include h hs hp in
theorem extend_leg (a : Cube ι) {q : ℤ} (β : Form ((X.obj a).pt s)) (db : β.HasDeg q) :
    ∃ α : Form (A), α.HasDeg q ∧ restrictLeg s X a α = β := by
  obtain ⟨a,rfl⟩ : ∃ b : Finset ι, op b = a := ⟨a.unop,rfl⟩
  induction a using Finset.induction_on with
  | empty => exact ⟨β,db,leg_empty s β⟩
  | @insert i a _ ih =>
    obtain ⟨u,du,_,eu,_⟩ := lift_forms h hs hp s (op a) i β db
      (Form.isFil_nonpos (show (0:ℤ) ≤ 0 from le_rfl) _) ∅
      (fun _ h => (Finset.notMem_empty _ h).elim)
    obtain ⟨α,da,eα⟩ := ih u du
    refine ⟨α,da,?_⟩
    exact (leg_comp s (step (op a) i) α).symm.trans
      ((congrArg (along X s (op a) i) eα).trans eu)

variable [Fintype ι] {s}
theorem restrict_defect {γ : FaceForms X s} {η : Cube ι → Form ((X.obj Cube.empty).pt s)}
    (e : ∀ a, restrictLeg s X a (η a) = γ a) (a : Cube ι) :
    restrictLeg s X a (defect η a) =
      faces X s γ a + Cx.sign a.unop.card • Form.d (γ a) := by
  rw [defect,faces,map_add,map_sum,map_zsmul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,← e (Cube.erase a i)]
    exact congrArg (fun z => Cube.sign a i • z)
      (leg_comp s (Cube.face (Cube.erase_subset a i)) _).symm
  · rw [← e a]
    exact congrArg (fun z => Cx.sign a.unop.card • z) (Form.d_pull _).symm

#print axioms extend_leg
#print axioms restrict_defect
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
