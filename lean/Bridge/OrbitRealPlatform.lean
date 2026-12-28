module
public import Bridge.OrbitRealThread
import OAI.NumberTheory.Transcendence.Geo.Betti.FinType

/-! Simultaneous rational measurement with an actual punctured-line
geometry. The exceptional finite field extension is chosen before the
Hall. The reference fiber is the prescribed marked member. -/
@[expose] public noncomputable section
set_option maxHeartbeats 880000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti PeriodBounds.MarkedSystems Curves

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    [Analytic.Connectivity] [AnalyticMoves]

structure Platform (H : Hall) where
  C : Cage H
  cusp : C.cusp
  large : C.large
  U : Set ℂ
  [connected : PathConnectedSpace U]
  t : U
  g : C(U,D.family.good)
  l : C(U,C.W.Pt)
  K : Cube (Fin F.n) ⥤ SchFT C.W.A
  M : D.family.Frame K
  b : ∀ s, M.g (C.W.seat (l s)) = g s
  e : C.W.loc C.W.zero = l t
  vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t)
  x : D.family.good
  n : ℕ
  γ : Fin n → πpath x x
  sharp : SharpVariation (D.family.packet.tr ℚ F.d ∘ γ)
  cap : Captures g γ
  χ : Sp C.W.A ⟶ Cultivation.P σ
  frame : IsPullback M.slice.map M.main.π A.f χ
  zero : Sp.map C.gate.ψ ≫ χ = Cuts.base H ≫ D.zero

attribute [instance] Platform.connected

variable [AnRegular]

theorem finite_at_zero : ∃ x : D.family.good, Module.Finite ℚ (D.family.packet.E ℚ F.d x) := by
  obtain ⟨K,M,_,_⟩ := D.model (u := D.zero) D.at_zero
  let x := M.g ratCx
  have hx : MVFinite (D.family.Y x) :=
    (M.main.mvFinite ratCx).homeomorph ((M.slice.homeo (t := ratCx) rfl).homeomorph _)
  exact ⟨x,MVFinite.finite_rel ℚ ℚ (subVal _) (A.S.mvFinite ratCx) hx _⟩

theorem platform (odd : Odd F.d) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      ∀ H : Hall, L ≤ H.E → Nonempty (D.Platform H) := by
  obtain ⟨x,fin⟩ := D.finite_at_zero
  obtain ⟨n,γ,sharp⟩ := sharp_loops D.family.sharpPencil odd x
  obtain ⟨b,hz,hm,o,v,cap⟩ := Arc.pointed_exists (U := D.good) D.family.open_good D.zero_mem γ
  obtain ⟨R⟩ := D.route b
  have bad (z : ℂ) (h : aeval z b.Q = 0) : aeval z R.p = 0 :=
    not_ne_iff.mp (fun ne => ((R.points z).mpr ne).1 h)
  obtain ⟨L,hL,supply⟩ := punctures ((R.points 1).mp o) (bad 0 hz) (bad (-1) hm)
  refine ⟨L,hL,fun H le => ?_⟩
  obtain ⟨C,h⟩ := supply H le
  obtain ⟨K,M,sq,read⟩ := D.model (u := R.travel h) (fun z => R.safe (R.leg h z))
  have := R.connected o
  refine ⟨{ C := C
            cusp := h.cusp
            large := h.large
            U := b.safe D.good
            t := ⟨1,o⟩
            g := b.map D.good
            l := R.along h
            K := K
            M := M
            b := fun s => Subtype.ext ((read _).trans (R.along_eq h s))
            e := R.start h o
            vert := ?_
            x := x
            n := n
            γ := γ
            sharp := sharp
            cap := cap
            χ := R.travel h
            frame := sq
            zero := R.back h o v }⟩
  intro s
  exact (C.ptBase H.a s.val (R.leaves h s)).trans
    (C.ptBase H.a 1 (R.leaves h ⟨1,o⟩)).symm

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
