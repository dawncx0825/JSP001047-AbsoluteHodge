module
public import Bridge.CuspTubeUniversal
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! A closed form supported away from the boundary determines a
relative class on a neighborhood of the actual marked special fiber.
The class reads back to the prescribed cohomology class and its
restrictions have the explicit ambient product representatives. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory ProjectiveLine Set Topology
open OAI.NumberTheory.Transcendence Geo Analytic Form Betti
open Disk.Shore.Compact
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 3400000
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {A : Type} [CommRing A] (F : Fiber A) {i : ℤ}

theorem Mask.realize {F : Fiber A} (M : F.Mask) {D : Type} [TopologicalSpace D] [Plots D] [CManifold D] [MetrizableSpace D]
    {u : C(D,F.X.pt F.s)} {hu : ∀ x, SmoothAt u x}
    (emb : IsEmbedding u) (im : range u = F.bdry) {x : subH ℂ F.bdry i}
    {a : Form (F.X.pt F.s)} {k : Set (F.X.pt F.s)}
    (hc : IsCompact k) (dis : Disjoint k F.bdry) (ha : a.SupportedIn k) (ca : d a = 0)
    (h : (relRestrictSmooth ℂ u hu).H i (subEquiv ℂ u F.bdry emb im i x) =
      relIntegralClass u hu i a 0) :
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
  obtain ⟨T,op,dc,hz⟩ := M.tube hc dis ha ca
  have sm : ∀ z, SmoothAt T.zero z := fun z => regAt_subtype.mpr (smoothAtAn F.s F.atZero z)
  have h0 : (relRestrictSmooth ℂ u hu).H i (subEquiv ℂ u F.bdry emb im i x) =
      relIntegralClass u hu i
        (pullGlobal ((subVal T.U).comp T.zero) (fun z => (sm z).subtype_val) (F.spread M.θ a)) 0 :=
    h.trans (congrArg (fun v => relIntegralClass u hu i v 0) (M.on_section a).symm)
  obtain ⟨y,hy,ev⟩ := read_open_tube T.op op emb im
    sm (m := T.mark) rfl (a := F.spread M.θ a) dc hz h0
  exact ⟨T,y,hy,dc,ev⟩

#print axioms Mask.realize
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
