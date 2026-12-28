module
public import Bridge.WeightedScreen
public import Bridge.MovingInertia
public import Bridge.MovingScreen
public import Bridge.ScreenPPSequence

/-! Intertwine unbounded integral turns before taking the subquotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
variable [Digit] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {S : Scale ℕ} {Z : Type} {b : ℕ → MarkedOrbitBranch W Z}
    {X : Screen W m} {Y : Screen W n}
    {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[Digit.val]


variable {L : GL m ℤ} {R : GL n ℤ}


variable [FullBand.Core] {k : LogScale S.U} {N : ℕ}
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {i : Γ → Z} (p : ∀ g j, Pick (b j).leaf (i g))
    (d : Γ → ℕ → ℤ)

omit [FullBand.Core] in
theorem GradedMap.pair (h : GradedMap X Y A)
    (inert : A * L.val = R.val * A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N) :
    ∃ M, Intertwines N (fun g => spun L (d g) (X.score S b (p g)))
      (fun g => spun R (d g) (Y.score S b (p g)))
      (fun _ _ => A) (fun _ => A.map dy) M := by
  obtain ⟨a,ha⟩ := inScale_some X.wt
  obtain ⟨b',hb⟩ := inScale_some Y.wt
  refine ⟨max a b',fun g => valid_at_cluster cl fx (p g),
    fun g => valid_at_cluster cl fy (p g),?_,?_,?_⟩
  · intro g j
    change -((max a b' : ℕ) : ℤ) ≤ X.wt j ∧ X.wt j ≤ _
    have := ha j
    omega
  · intro g j
    change -((max a b' : ℕ) : ℤ) ≤ Y.wt j ∧ Y.wt j ≤ _
    have := hb j
    omega
  · exact fun g => align_spun (d g) inert (fun j => h.action ((b j).jump (p g j)))

theorem GradedMap.inclusion (h : GradedMap X Y A) (anc : Anchors T P)
    (inert : A * L.val = R.val * A) (split : RetractsW X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N)
    (read : Reads T P (fun g => spun R (d g) (Y.score S b (p g)))) :
    Reads T P (fun g => spun L (d g) (X.score S b (p g))) := by
  obtain ⟨M,pair⟩ := h.pair p d inert cl fx fy
  exact read.comap anc pair fun g => h.inj (p g) k (T g).ξ cl split

theorem GradedMap.projection (h : GradedMap X Y A) (anc : Anchors T P)
    (inert : A * L.val = R.val * A) (split : SplitsW X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N)
    (read : Reads T P (fun g => spun L (d g) (X.score S b (p g)))) :
    Reads T P (fun g => spun R (d g) (Y.score S b (p g))) := by
  obtain ⟨M,pair⟩ := h.pair p d inert cl fx fy
  exact read.map anc pair fun g => h.onto (p g) k (T g).ξ cl split

end AbsoluteHodge.Bridge.OrbitFrame
