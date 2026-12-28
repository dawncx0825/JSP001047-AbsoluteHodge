module
public import Bridge.OpenTube
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! Tube realization without a smoothness hypothesis on the boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory ProjectiveLine Set Topology
open OAI.NumberTheory.Transcendence Geo Analytic Form Betti
open Disk.Shore.Compact
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2300000
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {A : Type} [CommRing A] {F : Fiber A} {i : ℤ}

theorem Mask.realizeOpen (M : F.Mask) {x : subH ℂ F.bdry i} {a : Form (F.X.pt F.s)}
    (h : OpenMatch x a) :
    ∃ (T : Tube F) (y : subH ℂ T.side i),
      T.read ℂ i y = x ∧ (∀ z ∈ T.U, (d (F.spread M.θ a)).ZeroAt z) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [Plots Z] (b : C(Z,T.U)) (hb : ∀ z, SmoothAt b z),
        (restrictSmooth ℂ Z).H i (pullH ℂ b i (πH ℂ (subVal T.side) i y)) =
          integralClass i (pullGlobal ((subVal T.U).comp b)
            (fun z => (hb z).subtype_val) (F.spread M.θ a)) := by
  have : Smooth F.X.π := F.M.snc.smooth
  have : Smooth F.total.π := (snc F.M).smooth
  have : IsProjective F.X.π := F.M.projective
  have : IsProjective F.total.π := projective F.M
  have : CompactSpace (F.X.pt F.s) := F.X.π.compactSpace_an F.s
  have : CompactSpace (F.total.pt F.s) := F.total.π.compactSpace_an F.s
  obtain ⟨k,hc,dis,ha⟩ := h.support
  obtain ⟨T,op,dc,hz⟩ := M.tube hc dis ha h.1
  have sm : ∀ z, SmoothAt T.zero z := fun z => regAt_subtype.mpr (smoothAtAn F.s F.atZero z)
  have h0 : OpenMatch x
      (pullGlobal ((subVal T.U).comp T.zero) (fun z => (sm z).subtype_val) (F.spread M.θ a)) :=
    (congrArg (OpenMatch x) (M.on_section a)).mpr h
  obtain ⟨y,hy,ev⟩ := OpenMatch.tube T.op op sm (m := T.mark) rfl dc hz h0
  exact ⟨T,y,hy,dc,ev⟩

#print axioms Mask.realizeOpen
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
