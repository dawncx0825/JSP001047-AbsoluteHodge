module
public import Bridge.OrbitRealUnwind
public import Bridge.OrbitRealTrial

/-! Geometric Taylor data before ramification. After multiplication by
a unit at the central fiber, the equation has derivative the chosen
transverse section. Its complement in the ambient variety is affine. -/
@[expose] public noncomputable section
set_option maxHeartbeats 620000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Polynomial Scheme.Hom
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation

variable {F : Farm} {σ : Type} [Fintype σ] (A : Trial F σ)
    {c : Bubble σ} (j : Arc.BoundaryJet c)

abbrev param (F : Farm) : ℚ[X] →+* (Cusp.Space F.X).Raw :=
  (prod.snd : Cusp.Space F.X ⟶ _).spCoord

abbrev lift (F : Farm) : F.X.X.Raw →+* (Cusp.Space F.X).Raw :=
  (prod.fst : Cusp.Space F.X ⟶ _).rawMap

def errorTerm : (Cusp.Space F.X).Raw :=
  A.toSeed.eqn prod.fst 0 (fun i => param F (j.s i)) (param F j.t)

theorem error_reg :
    ((prod.fst ≫ A.x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg (errorTerm A j) := by
  rw [comp_lineMap]
  exact A.toSeed.reg_eqn _ ((Cusp.Space F.X).regOn_zero _)
    (fun _ _ _ => regAt_spCoord ..) (fun _ _ => regAt_spCoord ..)

include j in
theorem expansion :
    naive A c = param F j.q * (param F X * lift F A.g - lift F A.b)
      + (param F X)^2 * errorTerm A j := by
  simp only [naive,Seed.eqn,j.Q,j.P,j.R,errorTerm,param,lift,map_mul,map_add,map_pow,
    zero_mul,zero_add]
  rw [show (∑ i, param F (X : ℚ[X]) ^ 2 * param F (j.s i) *
      (prod.fst : Cusp.Space F.X ⟶ _).rawMap (A.h i)) =
      param F X ^ 2 * ∑ i, param F (j.s i) * lift F (A.h i) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc ..]
  unfold param lift
  ring

theorem read_zero (p : ℚ[X]) :
    (Cusp.zero F.X).rawMap (param F p) = F.X.π.spCoord (p.eval 0) := by
  simp only [param, ← comp_spCoord,Cusp.zero,prod.lift_snd,spCoord_comp_map,coe_evalRingHom]

include j in
theorem central_value :
    (Cusp.zero F.X).rawMap (naive A c) = -(F.X.π.spCoord (j.q.eval 0) * A.b) := by
  rw [expansion A j]
  have h : (Cusp.zero F.X).rawMap (lift F A.b) = A.b := by
    change (RingHom.comp (Cusp.zero F.X).rawMap (prod.fst : Cusp.Space F.X ⟶ _).rawMap) A.b = _
    rw [← comp_rawMap,Cusp.zero,prod.lift_fst,id_rawMap,RingHom.id_apply]
  simp [read_zero,h]

include j in
theorem central_support (x : F.X.X) :
    IsUnit ((Cusp.zero F.X).rawMap (naive A c) x) ↔ x ∈ F.U := by
  rw [central_value A j,Pi.neg_apply,Pi.mul_apply,← neg_mul,← A.unit_b x]
  have hu : IsUnit (F.X.π.spCoord (j.q.eval 0) x) :=
    (isUnit_iff_ne_zero.mpr j.unit).map ((Pi.evalRingHom F.X.X.Os x).comp F.X.π.spCoord)
  exact ⟨isUnit_of_mul_isUnit_right,fun h => hu.neg.mul h⟩

theorem transverse_derivative :
    ∃ I : F.X.X.IdealSheafData, (∀ z, I.stalk z = Ideal.span {A.g z}) ∧
      F.X.π.SNC (fun i => Option.elim i I F.D) ∧ IsAffineOpen I.support.compl := by
  obtain ⟨I,e,h⟩ := A.transverse
  exact ⟨I,e,h,affine_seed A e⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
