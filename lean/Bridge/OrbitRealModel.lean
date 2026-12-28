module
public import Bridge.OrbitRealMember
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedCube
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFrame

/-! A map into the good coefficient open gives the entire geometric
frame, with closed intersections and the original main pullback. -/
@[expose] public noncomputable section
set_option maxHeartbeats 570000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits SFT
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    [Analytic.Connectivity] [AnalyticMoves] {T : Scheme.{0}}

theorem model {u : T ⟶ P σ} (safe : ∀ z, IsUnit (Sp.raw D.q (u z))) :
    ∃ (K : Cube (Fin F.n) ⥤ SFT T) (M : D.family.Frame K),
      IsPullback M.slice.map M.main.π A.f u ∧
        ∀ z, (M.g z).val = P.coordinates σ (u.pt z) := by
  have : IsSFT A.f := {}
  let Y : SFT T := ⟨_,pullback.snd A.f u⟩
  have sq : IsPullback (pullback.fst A.f u) Y.π A.f u := .of_hasPullback ..
  let s := D.slice (Y := Y) sq safe
  let K := Y.closedCube s.D
  have h : Cube.IsClosedCube K s.D := Y.isClosedCube s.D
  have c : s.IsCube K := ⟨h.cartesian,h.closed,h.range_axis⟩
  obtain ⟨p⟩ := Cube.exists_panel (X := K) h.axis
  exact ⟨K,⟨s,c,p⟩,sq,fun _ => rfl⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
