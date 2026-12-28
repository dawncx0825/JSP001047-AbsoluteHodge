module
public import Bridge.OrbitRealCentralSets

/-! Move the zero section to infinity in the ambient projective line,
keeping the relative boundary inside its vertical divisor. -/
@[expose] public noncomputable section
set_option maxHeartbeats 670000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cultivation
open scoped unitInterval

def pole (i : Fin 2) : Sp ℚ ⟶ PSpace (Fin 2) := center (Sp ℚ) i ≫ prod.snd

theorem pole_join : Joined ((pole 0).pt ratCx) ((pole 1).pt ratCx) := by
  have p (i : Fin 2) : Joined ((center (Sp ℚ) i).pt ratCx) (mkPt i ratCx 1) := by
    let e (z : ℂ) := (ofPoly ℚ i).pt (Ambient.Centered.evaluate z)
    have ec : Continuous e := (ofPoly ℚ i).continuous_pt.comp
      (Sp.continuous_pt fun p => p.continuous_aeval)
    have eq (z : ℂ) : e z = mkPt i ratCx z := by
      unfold e; rw [ofPoly_pt]
      congr 1
      · exact Subsingleton.elim ..
      · simp [Ambient.Centered.evaluate]
    rw [center_pt,← eq 0,← eq 1]
    exact ⟨(PathConnectedSpace.somePath (0:ℂ) 1).map ec⟩
  have e := (mkPt_eq_iff zero_ne_one ratCx ratCx (1:ℂ) 1).mpr ⟨rfl,one_mul _⟩
  have h := p 0
  rw [e] at h
  obtain ⟨q⟩ := h.trans (p 1).symm
  exact ⟨q.map (prod.snd : ProjectiveLine (Sp ℚ) ⟶ PSpace (Fin 2)).continuous_pt⟩

variable {d : ℕ} (F : Front d)

def combine (x : F.X.pt ratCx) (y : (PSpace (Fin 2)).pt ℂ) : F.pad.X.pt ratCx :=
  ⟨(Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).symm (x.val,y), Subsingleton.elim ..⟩

theorem combine_first (x : F.X.pt ratCx) (y) :
    (ProjectiveLine.π F.X.X).pt (F.combine x y).val = x.val :=
  congrArg Prod.fst ((Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).apply_symm_apply (x.val,y))

theorem combine_pole (x : F.X.pt ratCx) (i : Fin 2) :
    (F.combine x ((pole i).pt ratCx)).val = (center F.X.X i).pt x.val := by
  apply (Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).injective
  unfold combine
  rw [Homeomorph.apply_symm_apply]
  change (_,_) = (Scheme.Hom.pt (ProjectiveLine.π F.X.X) _,Scheme.Hom.pt prod.snd _)
  rw [← Scheme.pt.pt_comp _ (ProjectiveLine.π F.X.X),center_π,Scheme.pt.pt_id,
    ← Scheme.pt.pt_comp _ prod.snd,← map_snd F.X.π,← Category.assoc,center_map,
    Category.assoc,Scheme.pt.pt_comp,x.property]
  rfl

theorem motion : ∃ p : C(F.X.pt ratCx × I,F.pad.X.pt ratCx),
    (∀ x, p (x,0) = F.atZero.an ratCx x) ∧
    (∀ x, p (x,1) ∈ F.aside) ∧ ∀ x ∈ F.bdry, ∀ t, p (x,t) ∈ F.aside := by
  obtain ⟨q⟩ := pole_join
  let p : C(F.X.pt ratCx × I,F.pad.X.pt ratCx) :=
    ⟨fun z => F.combine z.1 (q z.2),
      ((Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (q.continuous.comp
          continuous_snd))).subtype_mk _⟩
  refine ⟨p,fun x => Subtype.ext ?_,fun x h => ?_,fun x hx t h => ?_⟩
  · change (F.combine x (q 0)).val = _
    rw [q.source,combine_pole]
    rfl
  · have a : (F.combine x (q 1)).val.support ∈ chart F.X.X 0 := h.2
    erw [q.target,combine_pole,center_pt,support_mkPt_iff one_ne_zero] at a
    exact not_isUnit_zero a
  · have a : (ProjectiveLine.π F.X.X) (F.combine x (q t)).val.support ∈ F.U := h.1
    erw [← Scheme.pt.support_pt,combine_first] at a
    exact hx a

end AbsoluteHodge.Bridge.Disk.Layers.Front
