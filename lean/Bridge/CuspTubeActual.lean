module
public import Bridge.CuspTubeRead
public import Bridge.CornerTube
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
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

def down : F.total ⟶ F.X := ⟨ProjectiveLine.π F.X.X,rfl⟩

theorem down_zero : (F.down.an F.s).comp (F.atZero.an F.s) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change (ProjectiveLine.π F.X.X).pt (F.atZero.an F.s x).val = x.val
  rw [F.with_zero,π_pt_mkPt]

def spread (θ : Form (F.total.pt F.s)) (a : Form (F.X.pt F.s)) :=
  θ * pullGlobal (F.down.an F.s) (smoothAtAn _ F.down) a

theorem spread_deg {θ : Form (F.total.pt F.s)} {a : Form (F.X.pt F.s)}
    (dt : θ.HasDeg 0) (da : a.HasDeg i) : (F.spread θ a).HasDeg i := by
  simpa only [spread,zero_add] using dt.mul (pull_global_deg (smoothAtAn F.s F.down) da)

theorem spread_fil {θ : Form (F.total.pt F.s)} {a : Form (F.X.pt F.s)}
    {p : ℤ} (fa : a.IsFil p) : (F.spread θ a).IsFil p :=
  (pull_global_fil (f := F.down.an F.s)
    (fun y => ((SFT.anPlotFunctor F.s).map F.down).regAt y) fa).mul_left θ

theorem spread_sub (θ : Form (F.total.pt F.s)) (a b : Form (F.X.pt F.s)) :
    F.spread θ a - F.spread θ b = F.spread θ (a-b) := by rw [spread,spread,spread,map_sub,mul_sub]

theorem realize_tube {D : Type} [TopologicalSpace D] [Plots D] [CManifold D] [MetrizableSpace D]
    {u : C(D,F.X.pt F.s)} {hu : ∀ x, SmoothAt u x}
    (emb : IsEmbedding u) (im : range u = F.bdry) {x : subH ℂ F.bdry i}
    {a : Form (F.X.pt F.s)} {k : Set (F.X.pt F.s)}
    (hc : IsCompact k) (dis : Disjoint k F.bdry) (ha : a.SupportedIn k) (ca : d a = 0)
    (h : (relRestrictSmooth ℂ u hu).H i (subEquiv ℂ u F.bdry emb im i x) =
      relIntegralClass u hu i a 0) :
    ∃ (T : Tube F) (θ : Form (F.total.pt F.s)) (y : subH ℂ T.side i),
      θ.HasDeg 0 ∧ T.read ℂ i y = x ∧ (∀ z ∈ T.U, (d (F.spread θ a)).ZeroAt z) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [Plots Z] (b : C(Z,T.U)) (hb : ∀ z, SmoothAt b z),
        (restrictSmooth ℂ Z).H i (pullH ℂ b i (πH ℂ (subVal T.side) i y)) =
          integralClass i (pullGlobal ((subVal T.U).comp b)
            (fun z => (hb z).subtype_val) (F.spread θ a)) := by
  have : Smooth F.X.π := F.M.snc.smooth
  have : Smooth F.total.π := (snc F.M).smooth
  have : IsProjective F.X.π := F.M.projective
  have : IsProjective F.total.π := projective F.M
  have : CompactSpace (F.X.pt F.s) := F.X.π.compactSpace_an F.s
  have : CompactSpace (F.total.pt F.s) := F.total.π.compactSpace_an F.s
  have closed : IsClosed F.aside := SFT.isClosed_anSet F.s F.away.isOpen.isClosed_compl
  have separated : Disjoint (F.atZero.an F.s '' k) F.aside := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨y,hy,rfl⟩ h'
    exact disjoint_left.mp dis hy ((F.corner.edge y).mp h')
  obtain ⟨θ,U,R,dt,op,rop,hu₀,sub,su,dc,zr,at0⟩ :=
    cutoff_tube (smoothAtAn F.s F.atZero) (smoothAtAn F.s F.down) F.down_zero
      hc ha ca closed separated
  have hs : F.special ⊆ U := fun z hz => (F.corner.cover z hz).elim
    (fun h => su (sub h)) (fun h => hu₀ h)
  let T : Tube F := ⟨U,op,hs,(subVal U) ⁻¹' R,fun z => sub z.property⟩
  have sm : ∀ z, SmoothAt T.zero z := fun z => regAt_subtype.mpr (smoothAtAn F.s F.atZero z)
  have h0 : (relRestrictSmooth ℂ u hu).H i (subEquiv ℂ u F.bdry emb im i x) =
      relIntegralClass u hu i
        (pullGlobal ((subVal T.U).comp T.zero) (fun z => (sm z).subtype_val) (F.spread θ a)) 0 :=
    h.trans (congrArg (fun v => relIntegralClass u hu i v 0) at0.symm)
  have hz (z : T.side) : (F.spread θ a).ZeroAt z.val.val := by
    simpa only [spread,ZeroAt,zero_mul] using (zr z.val.val z.property).mul
      (EqAt.refl (pullGlobal (F.down.an F.s) (smoothAtAn _ F.down) a) z.val.val)
  obtain ⟨y,hy,ev⟩ := read_open_tube T.op (rop.preimage (subVal U).continuous) emb im
    sm (m := T.mark) rfl (a := F.spread θ a) dc hz h0
  exact ⟨T,θ,y,dt,hy,dc,ev⟩

#print axioms realize_tube
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
