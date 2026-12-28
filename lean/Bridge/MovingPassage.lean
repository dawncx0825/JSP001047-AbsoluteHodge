module
public import Bridge.MovingScreen
public import Bridge.StrictSections
public import Bridge.ScreenPPSequence

/-! Pass a reading through a strict subobject or quotient, simultaneously
on an arbitrary family of selected marks. -/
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


variable {N : ℕ}
omit [Fintype n] [DecidableEq n] in
theorem valid_at_cluster (cl : MarkedOrbitBranch.Clusters S.U b) (fit : X.Fits N)
    {i} (p : ∀ j, Pick (b j).leaf i) : (X.score S b p).pack.Valid N := by
  have h := (close_picks p cl).eventually fit
  intro r
  fin_cases r
  · exact fuse_fits (h.mono fun _ e => e.1)
  · exact fuse_fits (h.mono fun _ e => e.2)
  · exact fuse_fits (h.mono fun _ e => e.2)

variable [FullBand.Core] {k : LogScale S.U}
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {i : Γ → Z} (p : ∀ g j, Pick (b j).leaf (i g))

omit [FullBand.Core] in
theorem Carries.pair (h : Carries X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N) :
    Intertwines N (fun g => X.score S b (p g)) (fun g => Y.score S b (p g))
      (fun _ _ => A) (fun _ => A.map dy) 0 where
  src g := valid_at_cluster cl fx (p g)
  dst g := valid_at_cluster cl fy (p g)
  sw _ := by change InScale 0 X.wt; simp [h.source,InScale]
  dw _ := by change InScale 0 Y.wt; simp [h.target,InScale]
  commute g := h.align (p g)

theorem Carries.subobject (h : Carries X Y A) (anc : Anchors T P)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N)
    (hi : Function.Injective (A.map cx).mulVec)
    (f : pull (A.map cx) (Y.F W.zero) = X.F W.zero)
    (g : pull (A.map cx) (Y.G W.zero) = X.G W.zero)
    (read : Reads T P (fun a => Y.score S b (p a))) :
    Reads T P (fun a => X.score S b (p a)) := by
  have e : Retracts X Y A :=
    ⟨strict_pull fy.self_of_nhds.1.finite hi f,strict_pull fy.self_of_nhds.2.finite hi g⟩
  exact read.comap anc (h.pair p cl fx fy) fun a => h.inj (p a) k (T a).ξ cl e

theorem Carries.quotient (h : Carries X Y A) (anc : Anchors T P)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N)
    (f : push (A.map cx) (X.F W.zero) = Y.F W.zero)
    (g : push (A.map cx) (X.G W.zero) = Y.G W.zero)
    (read : Reads T P (fun a => X.score S b (p a))) :
    Reads T P (fun a => Y.score S b (p a)) := by
  have e : SplitsOnto X Y A :=
    ⟨strict_push fx.self_of_nhds.1.finite.anti fy.self_of_nhds.1.finite f,
     strict_push fx.self_of_nhds.2.finite.anti fy.self_of_nhds.2.finite g⟩
  exact read.map anc (h.pair p cl fx fy) fun a => h.onto (p a) k (T a).ξ cl e

end AbsoluteHodge.Bridge.OrbitFrame
