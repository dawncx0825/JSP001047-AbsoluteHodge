module
public import Bridge.OrbitRealPunctures
import Mathlib.Analysis.Normed.Module.Connected

/-! Evaluate the rational measuring arc on the actual punctured
line leg an arbitrary Hall, with the required auxiliary value. -/
@[expose] public noncomputable section
set_option maxHeartbeats 555000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered.Route
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti PeriodBounds.MarkedSystems

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} {D : Centered A}
    {b : Bubble σ} (R : D.Route b)
    {H : Hall} {C : Cage H} (h : Cuts R.p C)

theorem at_rat {J : Type} [CommRing J] {f g : Sp ℚ ⟶ Sp J}
    (he : f.pt ratCx = g.pt ratCx) : f = g := by
  have e : Sp.map (algebraMap ℚ ℂ) ≫ f = Sp.map (algebraMap ℚ ℂ) ≫ g :=
    congrArg Scheme.pt.hom he
  have q : (algebraMap ℚ ℂ).comp (Sp.pre f) = (algebraMap ℚ ℂ).comp (Sp.pre g) := by
    apply_fun Sp.map
    · rw [Sp.map_comp,Sp.map_comp,Sp.map_pre,Sp.map_pre,e]
    · exact Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
  have j : Sp.pre f = Sp.pre g := RingHom.ext fun r =>
    (algebraMap ℚ ℂ).injective (DFunLike.congr_fun q r)
  exact (Sp.map_pre f).symm.trans ((congrArg Sp.map j).trans (Sp.map_pre g))

theorem at_center (o : 1 ∈ b.safe D.good) (v : b.val 1 = 0) :
    ∃ i : Sp ℚ ⟶ R.Y, i ≫ R.l = Cuts.one ∧ i ≫ R.u = D.zero := by
  have hl : range Cuts.one ⊆ range R.l := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y ratCx.support,← support_pt,Cuts.one_cx]
    exact R.hits 1 o
  let i := IsOpenImmersion.lift R.l Cuts.one hl
  have e : i ≫ R.l = Cuts.one := IsOpenImmersion.lift_fac ..
  refine ⟨i,e,at_rat ((P.coordinates σ).injective ?_)⟩
  have he : R.l.pt (i.pt ratCx) = evaluate 1 := by
    rw [← pt_comp,e,Cuts.one_cx]
  rw [pt_comp,(R.agrees _ _ he).2,v,D.coord_zero]

def leg : Sp C.W.A ⟶ R.Y :=
  IsOpenImmersion.lift R.l (Cuts.stage C) (by
    rintro _ ⟨z,rfl⟩
    exact (R.locus _).mpr (h.regular z))

@[reassoc] theorem leg_eq : R.leg h ≫ R.l = Cuts.stage C := IsOpenImmersion.lift_fac ..

def travel : Sp C.W.A ⟶ P σ := R.leg h ≫ R.u

theorem back (o : 1 ∈ b.safe D.good) (v : b.val 1 = 0) :
    Sp.map C.gate.ψ ≫ R.travel h = Cuts.base H ≫ D.zero := by
  obtain ⟨i,hi,he⟩ := R.at_center o v
  have a : Sp.map C.gate.ψ ≫ R.leg h = Cuts.base H ≫ i := by
    apply (cancel_mono R.l).mp
    rw [Category.assoc,Category.assoc,hi,R.leg_eq,h.gate]
  rw [travel,← Category.assoc,a,Category.assoc,he]

include h in
theorem leaves (z : b.safe D.good) :
    ∀ i ∈ C.holes, z.val ≠ H.a i := (h.free _ _).mp ((R.points _).mp z.property)

def along : C(b.safe D.good,C.W.Pt) :=
  ⟨fun z => C.pt H.a z.val (R.leaves h z),
    C.continuous_pt continuous_const continuous_subtype_val⟩

theorem start (o : 1 ∈ b.safe D.good) :
    C.W.loc C.W.zero = R.along h ⟨1,o⟩ := by
  rw [Hall.loc_zero]
  apply C.pt_ext
  · change C.baseHom.pt C.W.a = C.baseHom.pt (C.pt H.a 1 (R.leaves h ⟨1,o⟩))
    rw [C.ptBase]
    exact C.baseHom_anchored
  · change H.a (C.retraction C.w) = C.pt H.a 1 (R.leaves h ⟨1,o⟩) C.w
    rw [C.ptW,C.retraction_w,h.aux,map_one]

theorem along_eq (z : b.safe D.good) :
    P.coordinates σ ((R.travel h).pt (C.W.seat (R.along h z))) = b.val z.val := by
  rw [travel,pt_comp]
  apply (R.agrees z.val _ ?_).2
  rw [← pt_comp,R.leg_eq,Cuts.read,along]
  exact congrArg evaluate (C.ptW H.a z.val (R.leaves h z))

include R in
theorem connected (o : 1 ∈ b.safe D.good) : PathConnectedSpace (b.safe D.good) := by
  have ne : R.p ≠ 0 := fun e => (R.points _ |>.mp o) (by rw [e,map_zero])
  have dim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have fin : (b.safe D.good)ᶜ.Finite := by
    refine (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) ne)).subset ?_
    intro z hz
    change eval z _ = _
    rw [Polynomial.eval_map,← aeval_def]
    exact not_not.mp ((R.points z).not.mp hz)
  have a := Set.Countable.isPathConnected_compl_of_one_lt_rank dim fin.countable
  rw [compl_compl] at a
  exact isPathConnected_iff_pathConnectedSpace.mp a

end AbsoluteHodge.Bridge.Disk.Ambient.Centered.Route
