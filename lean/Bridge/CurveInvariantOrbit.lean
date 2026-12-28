module
public import Bridge.CurveInvariantMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! Monodromy orbits remaining in the Hodge locus are finite. Only the
return values of the given vector are tested. No connectedness or
equidimensionality of the fibers is required. -/
@[expose] public noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common Plate ExtQ Sing Module CategoryTheory AbsoluteHodge.Polar
open scoped Common.Analytic

variable {R : Type} [CommRing R] {A : Type} [TopologicalSpace A]
    {X : QP R} (h : X.Proj) {σ : Param R A} (T : X.Threaded σ)
    {a : A} (p : ℤ) (v : X.B (σ a) ℚ)

include h in
theorem finite_hodge_loops_dim {d : ℕ} (hd : X.Dim d)
    (hv : (X.B (σ a) ℚ).Deg (p+p) v)
    (hf : ∀ γ : PathQ a a, complexBetti (T.motionQ ℚ γ v) ∈ (X.MH (σ a)).F p) :
    (Set.range fun γ : PathQ a a => T.motionQ ℚ γ v).Finite := by
  obtain ⟨I,hI,i,hi⟩ := h.exists_closed
  let := Fintype.ofFinite I
  have : Mono i.hom := (Sch.mono_scheme_iff _).mp inferInstance
  have : CompactSpace (X.space.pt (σ a)) := X.space.compactSpace_pt_of_universallyClosed _
  let g := i.hom.fs (σ a)
  let w (γ : PathQ a a) := T.motionQ ℚ γ v
  have hdg (γ : PathQ a a) : (X.B (σ a) ℚ).Deg (p+p) (w γ) := (T.motionQ ℚ γ).deg₀ hv
  apply finite_lattice_orbit (X.finiteType_pt (σ a)) v w _
    (weylForm X (σ a) p g h hd) (weylForm_span_pos X (σ a) h hd p g w hdg hf)
  · intro γ
    dsimp only [w,complexBetti]
    rw [← T.motionQ_bCoeff]
    exact weylForm_loop T hd i h p γ ((bCoeff _ _).deg₀ hv)
  · intro γ
    obtain ⟨e,he⟩ := T.motionQ_homeo γ
    exact ⟨e,by dsimp only [w]; rw [he]⟩

include h in
theorem finite_hodge_loops (hv : (X.B (σ a) ℚ).Deg (p+p) v)
    (hf : ∀ γ : PathQ a a, complexBetti (T.motionQ ℚ γ v) ∈ (X.MH (σ a)).F p) :
    (Set.range fun γ : PathQ a a => T.motionQ ℚ γ v).Finite := by
  let I := Set.range X.dimAt
  let : Finite I := X.dims_finite
  let Y (i : I) := X.piece i
  let u (i : I) : Y i ⟶ X := X.pieceι i
  let f (x : X.B (σ a) ℚ) (i : I) := (u i).B (σ a) ℚ x
  have inj : Function.Injective f := by
    intro x y he
    have op (i : I) := (X.pieceι i).hom.isOpenEmbedding_app (σ a)
    have cl (i : I) := (X.pieceι i).hom.isClosedEmbedding_app (σ a)
    refine Sing.bPull_ext_clopen (fun i => (op i).isEmbedding)
      (fun i => ⟨(cl i).isClosed_range, (op i).isOpen_range⟩) ?_ x y (fun i => congrFun he i)
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
    exact ⟨⟨_, _, X.dimAt_support z⟩, (X.piece_app _ z).mpr rfl⟩
  let t (i : I) := (X.piece_proj h i).woven.threaded σ
  have fin (i : I) : (Set.range fun γ : PathQ a a => (t i).motionQ ℚ γ (f v i)).Finite := by
    refine finite_hodge_loops_dim (X.piece_proj h i) (t i) p _ (X.piece_dim i)
      (((u i).B (σ a) ℚ).deg₀ hv) ?_
    intro γ
    dsimp only [f,complexBetti]
    rw [(t i).motionQ_natural T ℚ (u i)]
    exact (bPull_bCoeff ((u i).cont (σ a)) (algebraMap ℚ ℂ).toAddMonoidHom _).symm ▸
      (QP.MH_pull (u i) (σ a)).f p (hf γ)
  apply Set.Finite.of_finite_image (f := f) _ inj.injOn
  apply (Set.Finite.pi' fin).subset
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩ i
  exact ⟨γ,(t i).motionQ_natural T ℚ (u i) γ v⟩

theorem finite_curve_orbit_of_hodge {k K : Type} [Field k] [Field K]
    {b : k →+* R} {r : k →+* K} (j : (Sch.spec b).pt r) (t : K →+* ℂ)
    (p : ℕ) (v : ((X.bc j.1).B t ℚ).slice (2*(p:ℤ))) (h : X.Proj)
    (hf : ∀ γ : PathQ ((Sch.spec b).map t rfl j) ((Sch.spec b).map t rfl j),
      (inflateN _ ℂ (2*(p:ℤ)) (emb ℂ
        (((h.woven.threaded (Param.spec b (t.comp r))).motionQ ℚ γ).slice (2*(p:ℤ)) v))).val ∈
          ((X.bc j.1).MH t).F p) :
    FiniteCurveOrbit h j t (2*(p:ℤ)) v := by
  let T := h.woven.threaded (Param.spec b (t.comp r))
  let x := (Sch.spec b).map t rfl j
  have deg : (X.B ((Param.spec b (t.comp r)) x) ℚ).Deg ((p:ℤ)+p) v.val := by
    rw [← two_mul]
    exact DG.mem_slice.mp v.property
  have H := finite_hodge_loops h T (a := x) p v.val deg (by
    intro γ
    have he := hf γ
    rw [inflateN_emb] at he
    exact he)
  unfold FiniteCurveOrbit
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply H.subset
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  exact ⟨γ,rfl⟩

end AbsoluteHodge.Bridge
