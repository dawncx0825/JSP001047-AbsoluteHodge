module
public import Bridge.OrbitRealTubeCover
public import OAI.NumberTheory.Transcendence.Geo.Smooth.A1

/-! The total space off the constant base locus is affine. Divide
the denominator-cleared equation plus its constant term by the
parameter to obtain a section of the original ample line bundle. -/
@[expose] public noncomputable section
set_option maxHeartbeats 740000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti LineBundle

variable {F : Farm} {σ : Type} [Fintype σ] (A : Trial F σ)
    {c : Bubble σ} (j : Arc.BoundaryJet c)

def slope : (Cusp.Space F.X).Raw :=
  A.toSeed.eqn prod.fst (param F j.q) (fun i => param F (X * j.s i)) (param F (X * j.t))

theorem slope_reg :
    ((prod.fst ≫ A.x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg (slope A j) := by
  rw [comp_lineMap]
  exact A.toSeed.reg_eqn _ (fun _ _ => regAt_spCoord ..)
    (fun _ _ _ => regAt_spCoord ..) (fun _ _ => regAt_spCoord ..)

theorem slope_eq : slope A j = param F j.q * lift F A.g + param F X * errorTerm A j := by
  simp only [slope,Seed.eqn,errorTerm,lift,map_mul,zero_mul,zero_add,mul_sub,
    Finset.mul_sum,mul_assoc,add_sub_assoc]

include j in
theorem naive_eq :
    naive A c = param F X * slope A j - param F j.q * lift F A.b := by
  rw [slope_eq,expansion A j];ring

abbrev openSlope (d : ℚ[X]) :=
  (Cusp.Space F.X).unitOpen (param F d * slope A j)

theorem reg_openSlope (d : ℚ[X]) :
    ((prod.fst ≫ A.x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg (param F d * slope A j) :=
  fun x => (slope_reg A j x).left_mul' (regAt_spCoord ..)

theorem affine_openSlope (d : ℚ[X]) : IsAffineOpen (openSlope A j d) := by
  have : IsFinite (prod.lift F.X.π A.x) := A.finite
  have : IsAffineHom (prod.snd : Sp ℚ ⨯ PSpace (Fin (F.r+2)) ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  have : IsAffineHom A.x := by rw [← prod.lift_snd F.X.π A.x];infer_instance
  have : IsAffineHom (prod.fst : Cusp.Space F.X ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' F.X.X (Sp ℚ[X])).flip (by infer_instance)
  have : IsProper (prod.snd : Cusp.Space F.X ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π (A1 ℚ).π) (IsProjective.isProper _)
  have ample : ((prod.fst : Cusp.Space F.X ⟶ _) ≫ A.x).lineMap
      (PSpace.O1 _ ^ (F.r+2)) |>.IsAmple :=
    ((PSpace.isAmple_O1 _).pow (by omega : 0 < F.r+2)).pull_affine _
  exact ample.isAffineOpen prod.snd (reg_openSlope A j d)

theorem mem_slope (d : ℚ[X]) (x : Cusp.Space F.X) :
    x ∈ openSlope A j d ↔ IsUnit (param F d x) ∧ IsUnit (slope A j x) := by
  rw [openSlope,(reg_openSlope A j d).mem_unitOpen,Pi.mul_apply]
  exact ⟨fun h => ⟨isUnit_of_mul_isUnit_left h,isUnit_of_mul_isUnit_right h⟩,
    fun h => h.1.mul h.2⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
