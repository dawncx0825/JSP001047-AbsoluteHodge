module
public import Bridge.ChartFamily
public import Bridge.ChartGraph

/-! A pencil in the coefficient cone. Only the points on the infinity
divisor require a separate submersion argument. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc PeriodBounds.MarkedSystems IteratedPeriods PeriodBounds.GeometricFamilies
variable {W : Hall} {M : AffineCompactification W.A}
    {L : (ambient M).X.Line} {d : Option ι → (ambient M).X.Raw}

variable [Connectivity] [Smooth (ambient M).π] [ConnectedSpace ((ambient M).pt (Sp.pt W.a.toRingHom))]
    (S : System (ambient M) L d) {m : ℕ} (dim : ∀ x, (ambient M).π.rdim x = m)
    {F : cone W M d → Space ι} (pr : ∀ t, F t = t.val.2)
    {U : Set (Space ι)} {D : Space ι} (cut : Through D U)
    (smooth : U ⊆ Chart.regular (ambient M) W.a.toRingHom d)
include S dim pr cut smooth
set_option maxHeartbeats 2000000

theorem line_pencil {P : (ι → ℂ) → Prop} {q : MvPolynomial ι ℂ} (ne : q ≠ 0)
    (edge : ∀ v, MvPolynomial.eval v q ≠ 0 → P v ∧
      ∀ p : PB F v, p.val.1.val.1.val.eval (d none) = 0 → CanMove (proj F v) ∅ p) :
    ∃ v N, P v ∧ IsPencil m F U v N := by
  have := Algebra.FiniteType.isNoetherianRing W.E W.A
  obtain ⟨Z,b,hb,j,sm,co,hd,hr,em,ej,mem,eq⟩ := domain S W.a.toRingHom dim
  have h (v) (x : Z.ratPt) (c : Z.π.Critical x.val ((perturb S b hb).fiber v)) :
      (v,value (perturb S b hb) v x) ∉ U :=
    fun hu => critical_bad S W.a.toRingHom b hb eq v x c (smooth hu)
  apply choose hd (perturb S b hb) hr cut h ne
  intro v hv
  obtain ⟨p,mv⟩ := edge v hv
  obtain ⟨l,openL,e,u⟩ := graph S b hb j ej em pr v
  exact ⟨p,l,openL,e,fun z hz =>
    mv z (not_ne_iff.mp (fun h => hz ((u z).mpr ((mem _).mpr h))))⟩

#print axioms line_pencil
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
