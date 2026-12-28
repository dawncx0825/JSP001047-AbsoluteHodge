module
public import Bridge.KernelRelative
public import Bridge.GateModels
/-! Apply the moving-boundary specialization theorem to the
decorated pencils used for the cycle test. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 1100000
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix Topology Scheme.pt Polynomial Puiseux
attribute [local instance] AnalyticMoves.assembled

theorem trimmed {R : Type} [CommRing R] {M : AffineCompactification R}
    {n : ℕ} (j : MovingJet M n) :
    (ambient M).π.SNC (fun i => Option.elim i j.I (boundary M)) := by
  let u : Option (M.Label ⊕ Fin 2) → Option ((M.Label ⊕ Fin 2) ⊕ Unit) :=
    Option.map Sum.inl
  have inj : Function.Injective u := by
    intro i k
    cases i <;> cases k <;> simp [u]
  have e : (fun i => Option.elim i j.I (boundary M)) =
      (fun i => Option.elim i j.I (withMarkers M)) ∘ u := by
    funext i
    cases i <;> rfl
  rw [e]
  exact j.transverse.restrict inj

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "M₀" => M.baseChange A.F.ψ
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
theorem model_reads {J : (Y₀).X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {A.h x})
    (sn : (Y₀).π.SNC (fun i => Option.elim i J (boundary (M₀)))) :
    Reads A.H.a.toRingHom (Y₀) A.sweep.I M.d := by
  let := (M₀).ft
  have := projective (M₀)
  have := (snc (M₀)).smooth
  obtain ⟨v,hv,_⟩ := A.j.power
  refine relative A.H.a.toRingHom WeakLefschetz.Compact.assembled
    (dimension (M₀)) A.j.two ⟨v,hv⟩ ?_ A.sweep.stalk A.j.ample
      A.j.section_w A.j.section_g A.regular A.free A.j.stalk (trimmed A.j) st sn
  intro y
  rw [A.j.units,boundary_range]

theorem decorated_reads (G : Decorated A) :
    Reads A.H.a.toRingHom (Y₀) A.sweep.I M.d :=
  model_reads A G.some.st G.some.ok

#print axioms decorated_reads
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
