module
public import Bridge.OrbitRealSlopePoints
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! Product coordinates for the actual finite chart on complex
points. -/
@[expose] public noncomputable section
set_option maxHeartbeats 640000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    {c : Bubble σ} {Y : SchFT ℚ} {i : Y ⟶ chart F}

def restore (F : Farm) (x : F.X.pt ratCx × ℂ) : (Cusp.Space F.X).pt ℂ :=
  joinPt x.1.val (evaluate x.2)

theorem restore_cont (F : Farm) : Continuous (restore F) :=
  (Scheme.pt.prodHomeomorph _ _).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (Trial.continuous_cx.comp continuous_snd))

def read (F : Farm) (x : (Cusp.Space F.X).pt ℂ) : F.X.pt ratCx × ℂ :=
  (⟨(Scheme.Hom.pt prod.fst x),Subsingleton.elim ..⟩,(Scheme.Hom.pt prod.snd x).toRingHom X)

theorem read_cont (F : Farm) : Continuous (read F) :=
  (continuous_pt prod.fst |>.subtype_mk _).prodMk
    ((Sp.continuous_toRingHom_apply _ _).comp (continuous_pt prod.snd))

theorem read_restore (F : Farm) (x : F.X.pt ratCx × ℂ) : read F (restore F x) = x := by
  unfold read restore
  rw [second,evaluate,Sp.toRingHom_pt]
  exact Prod.ext (Subtype.ext (first ..)) (aeval_X _)

theorem eval_restore (t : (Sp ℚ[X]).pt ℂ) : evaluate (t.toRingHom X) = t := by
  refine (congrArg Sp.pt ?_).trans (Sp.pt_toRingHom t)
  apply Polynomial.ringHom_ext
  · intro q
    exact DFunLike.congr_fun (Subsingleton.elim
      ((aeval (t.toRingHom X)).toRingHom.comp C) (t.toRingHom.comp C)) q
  · exact aeval_X _

theorem restore_read (F : Farm) (x : (Cusp.Space F.X).pt ℂ) : restore F (read F x) = x := by
  change joinPt (Scheme.Hom.pt prod.fst x)
    (evaluate ((Scheme.Hom.pt prod.snd x).toRingHom X)) = x
  rw [eval_restore]
  exact (Scheme.pt.prodHomeomorph _ _).symm_apply_apply x

def finiteCoord (i : Y ⟶ chart F) (y : Y.pt ratCx) := read F (i.hom.pt y.val)

theorem coord_eq (i : Y ⟶ chart F) (y : Y.pt ratCx) :
    restore F (finiteCoord i y) = i.hom.pt y.val := restore_read ..

theorem coord_emb (hi : i.hom.IsHypersurface (naive A c)) :
    IsEmbedding (finiteCoord i) := by
  have := hi.closed
  refine IsEmbedding.of_comp ((read_cont F).comp (i.hom.continuous_pt.comp continuous_subtype_val))
    (restore_cont F) ?_
  rw [show restore F ∘ finiteCoord i = i.hom.pt ∘ Subtype.val from funext (coord_eq i)]
  exact i.hom.isEmbedding_pt.comp .subtypeVal

theorem coord_hit (hi : i.hom.IsHypersurface (naive A c)) (y : Y.pt ratCx) :
    (finiteCoord i y).1 ∈ locus A c (finiteCoord i y).2 := by
  change ¬IsUnit (naive A c (restore F (finiteCoord i y)).support)
  rw [coord_eq,support_pt]
  exact (hi.mem_range_iff _).mp ⟨_,rfl⟩

theorem coord_onto (hi : i.hom.IsHypersurface (naive A c)) {z : ℂ} {b : F.X.pt ratCx}
    (hb : b ∈ locus A c z) : ∃ y : Y.pt ratCx, finiteCoord i y = (b,z) := by
  change ¬IsUnit (naive A c (restore F (b,z)).support) at hb
  rw [← eval_ne_zero_iff,not_ne_iff,← hi.mem_range_pt_iff] at hb
  obtain ⟨y,hy⟩ := hb
  exact ⟨⟨y,Subsingleton.elim ..⟩,(congrArg (read F) hy).trans (read_restore ..)⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
