module
public import Bridge.OrbitRealGateProjection
public import Bridge.OrbitRealCentralRead

/-! Once the specialization to total middle cohomology is injective
and restricts ambient classes, the original relative group injects
through the actual marked primitive quotient. -/
@[expose] public noncomputable section
set_option maxHeartbeats 900000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [AnRegular]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (B : Output O P)

def immersion : C(O.D.family.Y (P.g P.t),F.pad.X.pt ratCx) :=
  (O.D.family.p.an ratCx).comp (subVal _)

abbrev Middle (F : Front d) := cohom ℚ F.special F.pad.r

abbrev Ordinary (P : O.D.Platform H) :=
  cohom ℚ (O.D.family.Y (P.g P.t)) F.pad.r

structure Specializes (P : O.D.Platform H) (sp : F.Middle →ₗ[ℚ] Ordinary P) : Prop where
  faithful : Function.Injective sp
  constant (w) : sp (pullH ℚ (subVal F.special) F.pad.r w) =
    pullH ℚ (immersion (P := P)) F.pad.r w

def transfer (sp : F.Middle →ₗ[ℚ] Ordinary P) :
    subH ℚ F.bdry F.pad.r →ₗ[ℚ] (Fin B.det.n → ℚ) :=
  B.det.project ∘ₗ sp ∘ₗ F.central ℚ F.pad.r

theorem faithful_transfer [Purity] (wl : WeakLefschetz.Boundary)
    {sp : F.Middle →ₗ[ℚ] Ordinary P} (h : Specializes P sp) :
    Function.Injective (transfer B sp) := by
  apply F.survives sp B.det.project h.faithful
  intro x hx
  obtain ⟨w,hw⟩ := (B.det.projected_ambient (O.D.onto wl) x).mp hx
  exact ⟨w,(h.constant w).trans hw⟩

omit [Digit] [AnRegular] in
theorem equation {c : Bubble O.σ} {r : ℕ} (h : Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ) :
    (prod.lift (P.M.slice.map ≫ O.A.p) P.M.main.π).IsHypersurface
      ((prod.map (𝟙 _) (Cuts.stage P.C ≫ Centered.power r)).rawMap (Centered.naive O.A c)) :=
  Centered.naive_pull h P.frame

end AbsoluteHodge.Bridge.Disk.Layers.Front
