module
public import Bridge.OrbitRealBaseChange
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFrame

/-! Realize the comparison on a measuring slice. The inverses of the
individual fiber maps vary continuously by the relative closed embedding. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems

variable {W : Hall} {S : Type} [TopologicalSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}
    (A : G.Slice Y) (e : ∀ s, A.g (W.seat (l s)) = g s)

def inverse (s : S) : G.Y (g s) ≃ₜ Y.pt (W.seat (l s)) :=
  ((A.homeo (e s)).homeomorph _).symm

def totalPoint (q : G.packet.probe g) : Y.X.pt ℂ :=
  (inverse A e q.val.2 ⟨q.val.1,q.property⟩).val

theorem totalPoint_val (q : G.packet.probe g) :
    A.map.pt (totalPoint A e q) = q.val.1.val :=
  congrArg (fun v : G.Y (g q.val.2) => v.val.val)
    ((inverse A e q.val.2).symm_apply_apply ⟨q.val.1,q.property⟩)

theorem totalPoint_base (q : G.packet.probe g) :
    Y.π.pt (totalPoint A e q) = W.seat (l q.val.2) :=
  (inverse A e q.val.2 ⟨q.val.1,q.property⟩).property

theorem totalPoint_continuous : Continuous (totalPoint A e) := by
  have : IsClosedImmersion (prod.lift Y.π A.p) := A.closed
  apply ((Scheme.pt.prodHomeomorph (Sp W.A) F.X.X).isEmbedding.comp
    ((prod.lift Y.π A.p).isEmbedding_pt)).continuous_iff.mpr
  have c : Continuous (fun q : G.packet.probe g =>
      (W.seat (l q.val.2),G.p.hom.pt q.val.1.val)) :=
    (W.seat.continuous.comp (l.continuous.comp continuous_subtype_val.snd)).prodMk
      (G.p.hom.continuous_pt.comp (continuous_subtype_val.comp continuous_subtype_val.fst))
  refine c.congr fun q => ?_
  change (_,_) = (Scheme.Hom.pt prod.fst _, Scheme.Hom.pt prod.snd _)
  rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,prod.lift_fst,prod.lift_snd,
    totalPoint_base,← totalPoint_val A e q,← Scheme.pt.pt_comp]

def tame : Projection G.packet g l Y where
  src := ⟨_, totalPoint_continuous A e⟩
  square := totalPoint_base A e

theorem tame_homeo (s : S) : IsHomeomorph ((tame A e).atPoint s) :=
  (inverse A e s).isHomeomorph

end AbsoluteHodge.Bridge.Disk.Projection
