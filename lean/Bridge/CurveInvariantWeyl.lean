module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
public import Bridge.CurveInvariantLattice
public import Polar.Primitive
public import Polar.WeylShift
public import Polar.Harmonic
public import Polar.Fubini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-! The Weyl pairing on arbitrary complex fibers. Its positivity is required
only on real classes of the indicated Hodge type. -/
@[expose] public noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate Sing Module CategoryTheory AbsoluteHodge.Polar
open scoped Common.Analytic ComplexOrder

variable {R : Type} [CommRing R] (X : QP R) (h : X.Proj) {d : ℕ} (hd : X.Dim d)
    (s : R →+* ℂ) (p : ℤ)
local notation "C" => X.scene s

def smoothPeriod := LinearEquiv.ofBijective (C).per_linear.map (C).per_bijective

theorem smoothPeriod_deg (x : X.B s ℂ) {n : ℤ} (hx : (X.B s ℂ).Deg n x) :
    (C).dR.H.Deg n ((smoothPeriod X s).symm x) := by
  apply (C).per.deg_of₀ (C).per_bijective.injective
  change (X.B s ℂ).Deg n ((smoothPeriod X s) _)
  rwa [LinearEquiv.apply_symm_apply]

theorem smoothPeriod_real (x : X.B s ℂ)
    (hx : bCoeff _ (starRingEnd ℂ).toAddMonoidHom x = x) :
    (C).dRBar.H ((smoothPeriod X s).symm x) = (smoothPeriod X s).symm x := by
  apply (C).per_bijective.injective
  rw [Stage.per_dRBar]
  have e : (C).per ((smoothPeriod X s).symm x) = x := (smoothPeriod X s).apply_symm_apply x
  rw [e]; exact hx

variable [CompactSpace (X.space.pt s)] (g : Kahler (C))

def bettiWeyl (g : Kahler (C)) (hd : X.Dim d) : X.B s ℂ →ₗ[ℂ] X.B s ℂ := by
  let dim : ∀ y, ((C).cdim y : ℤ) = d := fun y => by rw [hd.cdim]
  exact (smoothPeriod X s).toLinearMap ∘ₗ
    ((harmonicWeyl g dim) ∘ₗ (smoothPeriod X s).symm.toLinearMap)

def weylForm (p : ℤ) (g : Kahler (C)) (h : X.Proj) (hd : X.Dim d) : X.B s ℂ →ₗ[ℂ] X.B s ℂ →ₗ[ℂ] ℂ := by
  exact (-1:ℂ)^p • (X.pd h s ℂ).compl₂ (bettiWeyl X s g hd)

theorem weylForm_pos (p : ℤ) (g : Kahler (C)) (h : X.Proj) (hd : X.Dim d) (x : X.B s ℂ) (hx : (X.B s ℂ).Deg (p+p) x)
    (hf : x ∈ (X.MH s).F p)
    (hr : bCoeff _ (starRingEnd ℂ).toAddMonoidHom x = x) (hn : x ≠ 0) :
    0 < (weylForm X s p g h hd x x).re := by
  let u := (smoothPeriod X s).symm x
  have e : (C).per u = x := (smoothPeriod X s).apply_symm_apply x
  have hbar : (C).dRBar.H u = u := smoothPeriod_real X s x hr
  have hF : u ∈ ((C).dRF p).hIm := by rw [← (X.dRF_tracks s h p).mem, e]; exact hf
  have dim : ∀ y, ((C).cdim y : ℤ) = d := fun y => by rw [hd.cdim]
  have ht (a) (ha) : X.trace h s ℂ ((C).per ((C).dR.cl a ha)) = (C).integral a.val := by
    rw [QP.trace_eq]
    exact (C).orientation.classic_per (hd.rdim _) ha
  have pos := Weyl_trace_pos g dim (fun y => X.trace h s ℂ ((C).per y)) ht
    (smoothPeriod_deg X s x hx) hF (by rw [show (C).dRBar.H _ = _ from hbar]; exact hF)
    (by exact (map_ne_zero_iff _ (smoothPeriod X s).symm.injective).mpr hn)
  change 0 < (-1:ℂ)^p * X.trace h s ℂ ((C).per
    ((C).dRCup.H u (harmonicWeyl g dim ((C).dRBar.H u)))) at pos
  rw [hbar,Stage.per_dRCup,e] at pos
  exact (Complex.pos_iff.mp pos).1

theorem weylForm_span_pos (h : X.Proj) {d : ℕ} (hd : X.Dim d)
    (p : ℤ) (g : Kahler (C)) {I : Type} (w : I → X.B s ℚ)
    (hdg : ∀ i, (X.B s ℚ).Deg (p+p) (w i))
    (hf : ∀ i, complexBetti (w i) ∈ (X.MH s).F p)
    (x : X.B s ℂ)
    (hx : x ∈ Submodule.span ℝ (Set.range fun i => complexBetti (w i))) (hn : x ≠ 0) :
    0 < (weylForm X s p g h hd x x).re := by
  have := betti_real_tower (X.finiteType_pt s)
  have step : (X.B s ℂ).Deg (p+p) x ∧ x ∈ (X.MH s).F p ∧
      bCoeff _ (starRingEnd ℂ).toAddMonoidHom x = x := by
    clear hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      refine ⟨(bCoeff _ _).deg₀ (hdg i),hf i,?_⟩
      dsimp only [complexBetti]; rw [bCoeff_bCoeff]
      have eq : (starRingEnd ℂ).toAddMonoidHom.comp (algebraMap ℚ ℂ).toAddMonoidHom =
          (algebraMap ℚ ℂ).toAddMonoidHom := by ext; simp
      rw [eq]
    | zero => exact ⟨DG.deg_zero ..,((X.MH s).hodge.F p).zero_mem,map_zero _⟩
    | add _ _ _ _ a b =>
      exact ⟨a.1.add b.1, ((X.MH s).hodge.F p).add_mem a.2.1 b.2.1, by rw [map_add,a.2.2,b.2.2]⟩
    | smul r x _ a =>
      have lin := bCoeff_linear (X.pt s) (starRingEnd ℂ).toAddMonoidHom ℝ
        (by intro c z; simp [Complex.real_smul])
      refine ⟨a.1.smul r,?_,(lin r x).trans (congrArg (r • ·) a.2.2)⟩
      rw [← IsScalarTower.algebraMap_smul ℂ]
      exact ((X.MH s).hodge.F p).smul_mem _ a.2.1
  exact weylForm_pos X s p g h hd x step.1 step.2.1 step.2.2 hn

end AbsoluteHodge.Bridge
