module
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamPencil
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Perturb
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! Adapted from OpenAI/math 0364b3e0, FamCultivation.joinedIn_open and
linked_total. Work on the relative complex points of the critical model.
In particular no uniqueness of a map from the coefficient field to ℂ is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ


lemma joinedIn_open [Connectivity] {X : SchFT ℂ}
    [Smooth X.π] [PreirreducibleSpace X.X]
    (U : X.X.Opens) (x y : X.ratPt)
    (hx : x.val.support ∈ U) (hy : y.val.support ∈ U) :
    JoinedIn {z : X.ratPt | z.val.support ∈ U} x y := by
  let Y := X.openSub U
  let i : Y ⟶ X := X.openImm U
  obtain ⟨a,rfl⟩ := (i.mem_range_analytic_pt x).mpr ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨b,rfl⟩ := (i.mem_range_analytic_pt y).mpr ⟨⟨_,hy⟩,rfl⟩
  have : Smooth Y.π := by rw [← i.over]; infer_instance
  have : PreirreducibleSpace Y.X := i.hom.isOpenEmbedding.preirreducibleSpace
  have := (Connectivity.preconn_iff Y (Sp.pt (.id ℂ))).mpr inferInstance
  have : ConnectedSpace Y.ratPt := ⟨⟨a⟩⟩
  have := CManifold.lpc Y.ratPt
  have : PathConnectedSpace Y.ratPt := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined a b
  refine ⟨γ.map (i.continuous_pt _), fun t ↦ ?_⟩
  exact (γ t).val.support.property

def value (R : Perturbation ι Y) (s : ι → ℂ) (x : Y.ratPt) :=
  x.val.eval (R.fiber s)

theorem continuousCoords :
    Continuous (fun s : (V).ratPt => Params.coord s) := by
  refine continuous_pi fun i => ?_
  have e (s : (V).ratPt) : Params.coord s i = s.val.eval (Params.x ℂ i) := by
    change _ = s.val.eval (Sp.raw _)
    rw [Params.eval_raw,MvPolynomial.eval_X]
  simp_rw [e]
  exact continuous_iff_continuousAt.mpr fun x =>
    (Scheme.pt.continuousAt_eval (Params.reg_x ℂ i _ trivial)).comp continuousAt_subtype_val

theorem continuousValue (R : Perturbation ι Y) (M : R.Model) :
    Continuous (fun z : M.C.ratPt =>
      (Params.coord (M.f.pt z), value R (Params.coord (M.f.pt z)) (M.p.pt z))) := by
  refine (continuousCoords.comp (M.f.continuous_pt _)).prodMk ?_
  have e (z : M.C.ratPt) :
      value R (Params.coord (M.f.pt z)) (M.p.pt z) = (M.i.pt z).val.eval R.total := by
    rw [M.pt_eq_pairPt]
    exact (R.pair_fiber ..).1.symm
  simp_rw [e]
  exact continuous_iff_continuousAt.mpr fun z =>
    (Scheme.pt.continuousAt_eval (R.reg_total _ trivial)).comp
      (continuous_subtype_val.comp (M.i.continuous_pt _)).continuousAt

#print axioms continuousValue
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
