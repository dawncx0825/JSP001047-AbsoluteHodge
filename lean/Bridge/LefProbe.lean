module
public import Bridge.PathTrace
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Polarizing

/-! A class in degree two of a probe defines one Lefschetz form
in flat coordinates. No rational normalization of the class is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell
set_option maxHeartbeats 1300000
attribute [local instance] AnRegular.assembled StiffGeometry.assembled

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (f : C(X,Z)) (g : C(Y,Z)) (hf : ∀ i, Function.Bijective (pullH ℂ f i))
  (hg : ∀ i, Function.Bijective (pullH ℂ g i))

def transfer (i : ℤ) : cohom ℂ X i ≃ₗ[ℂ] cohom ℂ Y i :=
  (LinearEquiv.ofBijective _ (hf i)).symm.trans (LinearEquiv.ofBijective _ (hg i))

theorem transfer_pull {i : ℤ} (z : cohom ℂ Z i) :
    transfer f g hf hg i (pullH ℂ f i z) = pullH ℂ g i z := by
  have h : (LinearEquiv.ofBijective _ (hf i)).symm (pullH ℂ f i z) = z :=
    (LinearEquiv.ofBijective _ (hf i)).symm_apply_apply z
  rw [transfer,LinearEquiv.trans_apply,h]
  all_goals rfl

theorem transfer_cup :
    (cupOp ℂ X).Maps (cupOp ℂ Y) (fun i => transfer f g hf hg i) := by
  intro i j k h x y
  obtain ⟨a,rfl⟩ := (hf i).surjective x
  obtain ⟨b,rfl⟩ := (hf j).surjective y
  dsimp only
  rw [cupOp_cup,← pullH_cupH,transfer_pull,transfer_pull,transfer_pull,pullH_cupH]
  all_goals rfl

include hf hg in
theorem lef_probe [Module.Finite ℂ (cohom ℂ X 0)] {d : ℕ} {i : ℤ} (ω : cohom ℂ Z 2)
    {B : cohom ℂ X i →ₗ[ℂ] cohom ℂ X i →ₗ[ℂ] ℂ}
    {D : cohom ℂ Y i →ₗ[ℂ] cohom ℂ Y i →ₗ[ℂ] ℂ}
    (hB : (cupOp ℂ X).LefForm d (pullH ℂ f 2 ω) i B)
    (hD : (cupOp ℂ Y).LefForm d (pullH ℂ g 2 ω) i D) (u v : cohom ℂ Z i) :
    B (pullH ℂ f i u) (pullH ℂ f i v) = D (pullH ℂ g i u) (pullH ℂ g i v) := by
  let e := transfer f g hf hg
  have hz : e 2 (pullH ℂ f 2 ω) = (1:ℂ) • pullH ℂ g 2 ω := by
    rw [one_smul]
    exact transfer_pull f g hf hg ω
  have h : D (e i (pullH ℂ f i u)) (e i (pullH ℂ f i v)) =
      (1:ℂ) ^ i * (RingEquiv.refl ℂ) (B (pullH ℂ f i u) (pullH ℂ f i v)) :=
    CupOp.Maps.lefForm (f := fun j => (e j).toLinearMap.toAddMonoidHom)
      (transfer_cup f g hf hg) (a := (1:ℂ)) one_ne_zero hz (.refl _)
      (fun j r z => (e j).map_smul r z) (e 0).bijective (cupOp_negative ℂ X) hB hD _ _
  simpa only [e,transfer_pull,one_zpow,one_mul,RingEquiv.refl_apply] using h.symm
end

variable {W : Hall} {J : Type} [Fintype J] {Y : SchFT W.A} {i : ℤ}
    (m : Marking W J (single Y) i) (p : C(↑unitInterval,W.Mark))

abbrev markClass (x : W.Mark) (v : J → ℚ) :=
  extendH ℚ ℂ _ i (readFiber m x v)

theorem lifted (v : J → ℚ) :
    ∃ w : cohom ℂ (track (basepath p) Y) i, ∀ t,
      pullH ℂ (atTime (basepath p) Y t) i w = markClass m (p t) v := by
  choose u hu using fun j => m.flat p j
  let z := ∑ j, v j • u j
  refine ⟨extendH ℚ ℂ _ i (singleS (SFT.anProbe (basepath p)) ℚ i Y z),fun t => ?_⟩
  have e : singleB (basepath p t) ℚ i Y ((single Y).evB ℚ i (basepath p) t rfl z) =
      pullH ℚ (atTime (basepath p) Y t) i (singleS (SFT.anProbe (basepath p)) ℚ i Y z) :=
    singleS_natS (SFT.anFunctor (basepath p t)) ℚ _ z
  rw [← extendH_pullH,← e]
  simp only [z,basepath,map_sum,map_smul,hu,markClass,readFiber,LinearEquiv.trans_apply,
    Module.Basis.equivFun_symm_apply]
  all_goals rfl

theorem time_bijective [Smooth Y.π] [IsProper Y.π] (t : unitInterval) (k : ℤ) :
    Function.Bijective (pullH ℂ (atTime (basepath p) Y t) k) :=
  (SFT.rigid_of_smooth (X := Y) (basepath p)).qiso ℂ (.id _) t (.interval _) rfl k

#print axioms lef_probe
#print axioms lifted
#print axioms time_bijective
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
