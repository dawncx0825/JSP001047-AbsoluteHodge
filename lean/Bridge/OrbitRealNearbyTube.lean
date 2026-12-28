module
public import Bridge.OrbitRealNearbyIncidence
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! Arbitrarily near the cusp all ordinary fibers are contained in
any given ambient neighborhood of the boundary. -/
@[expose] public noncomputable section
set_option maxHeartbeats 130000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt Filter Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A) {c : Bubble σ}

theorem punctured (o : 1 ∈ c.safe D.good) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ c.safe D.good := by
  obtain ⟨R⟩ := D.route c
  have ne : R.p ≠ 0 := fun e => (R.points _ |>.mp o) (by rw [e,map_zero])
  apply nhdsNE_le_cofinite
  refine mem_cofinite.mpr ?_
  refine (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) ne)).subset ?_
  intro z hz
  change eval z _ = _
  rw [Polynomial.eval_map,← aeval_def]
  exact not_not.mp ((R.points z).not.mp hz)

theorem join_zero (x : F.X.pt ratCx) :
    joinPt x.val (evaluate 0) = (Cusp.zero F.X).pt x.val := by
  apply (Scheme.pt.prodHomeomorph _ _).injective
  rw [joinPt,Homeomorph.apply_symm_apply]
  change (_,_) = (Scheme.Hom.pt prod.fst _,Scheme.Hom.pt prod.snd _)
  rw [Cusp.zero,← pt_comp _ prod.fst,← pt_comp _ prod.snd,prod.lift_fst,prod.lift_snd,
    pt_id,pt_comp,x.property]
  refine Prod.ext rfl ?_
  change evaluate 0 = (Sp.map (evalRingHom 0)).pt ratCx
  rw [show ratCx = Sp.pt (algebraMap ℚ ℂ) from rfl,Sp.map_pt,evaluate]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

theorem near_open {S : Type} [TopologicalSpace S] [CompactSpace S]
    {U : Set S} (op : IsOpen U) (f : ℂ × S → Prop)
    (o : IsOpen {p | f p}) (g : ∀ x, ¬f (0,x) → x ∈ U) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ x, ¬f (z,x) → x ∈ U := by
  obtain ⟨V,W,hV,_,v,w,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℂ))) (op.isClosed_compl.isCompact) o (by
      rintro ⟨z,x⟩ ⟨rfl : z = 0,hx⟩
      exact by_contra fun e => hx (g x e))
  filter_upwards [hV.mem_nhds (v (Set.mem_singleton _))] with z hz x bad
  exact by_contra fun hx => bad (sub ⟨hz,w hx⟩)

theorem tube_open (A : Trial F σ) (c : Bubble σ) :
    IsOpen {a : ℂ × F.X.pt ratCx |
      IsUnit (naive A c (joinPt a.2.val (evaluate a.1)).support)} := by
  let t (a : ℂ × F.X.pt ratCx) := joinPt a.2.val (evaluate a.1)
  have tc : Continuous t := (Scheme.pt.prodHomeomorph F.X.X (Sp ℚ[X])).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (Trial.continuous_cx.comp continuous_fst))
  have s : {a | IsUnit (naive A c (t a).support)} =
      (fun a => (t a).support) ⁻¹' (Cusp.Space F.X).unitOpen (naive A c) :=
    Set.ext fun a => (naive_reg A c).mem_unitOpen.symm
  exact s.symm ▸ ((Cusp.Space F.X).unitOpen (naive A c)).isOpen.preimage
    (Scheme.pt.continuous_support.comp tc)

theorem tube (A : Trial F σ) (j : Arc.BoundaryJet c)
    {U : Set (F.X.pt ratCx)} (op : IsOpen U)
    (h : ∀ x : F.X.pt ratCx, x.val.support ∉ F.U → x ∈ U) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ x : F.X.pt ratCx,
      ¬IsUnit (naive A c (joinPt x.val (evaluate z)).support) → x ∈ U := by
  have := IsProjective.isProper F.X.π
  have : CompactSpace (F.X.pt ratCx) := F.X.π.compactSpace_an _
  refine near_open op _ (tube_open A c) (fun x e => h x ?_)
  change ¬ IsUnit (naive A c (joinPt x.val (evaluate 0)).support) at e
  rw [join_zero,support_pt,← isUnit_rawMap,central_support A j] at e
  exact e

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
