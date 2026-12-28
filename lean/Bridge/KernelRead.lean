module
public import Bridge.KernelDetect
/-! Transfer detection from the compactification to the actual
hypersurface in its ambient family. The result refers just to the
restriction maps from a prescribed neighborhood to two fibers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Metric Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R] (s : R →+* ℂ) (Y : SchFT R)
    (I : (family Y).X.IdealSheafData)

abbrev atTime (t : ℂ) := Sp.pt (eval₂RingHom s t)
def area (U : Set ℂ) : Set ((family Y).X.pt ℂ) :=
  {x | x.support ∈ I.support ∧ ∃ z ∈ U, (family Y).π.pt x = atTime s z}
def level (z : ℂ) : Set ((family Y).X.pt ℂ) :=
  {x | x.support ∈ I.support ∧ (family Y).π.pt x = atTime s z}
abbrev stage {U : Set ℂ} {z : ℂ} (h : z ∈ U) : C(level s Y I z,area s Y I U) :=
  inc (show level s Y I z ⊆ area s Y I U from fun _ hx => ⟨hx.1,z,h,hx.2⟩)

def Reads (d : ℕ) : Prop :=
  ∀ U ∈ 𝓝 (0:ℂ), ∃ z ∈ U, z ≠ 0 ∧ ∀ (h : z ∈ U) (h₀ : (0:ℂ) ∈ U)
    (c : cohom ℚ (area s Y I U) d), pullH ℚ (stage s Y I h) d c = 0 →
      pullH ℚ (stage s Y I h₀) d c = 0

section
variable {K : Type} [Field K] (σ : K →+* ℂ) {B : SchFT K} {W : SchFT K}
    {P : (family B).X.IdealSheafData} (a : forget (total P) ⟶ W) [IsOpenImmersion a.hom]
    {U : Set ℂ} (ne : 1 ∉ U)

def levelMap (P : (family B).X.IdealSheafData) (z : ℂ) :
    C((total P).pt (point σ z),level σ B P z) where
  toFun x := ⟨(incl P).pt x.val,(total_hit P _).mp (mem_range_self ..),by
    rw [← pt_comp,show incl P ≫ (family B).π = (total P).π from ((family B).closedImm P).over]
    exact x.property⟩
  continuous_toFun := ((incl P).continuous_pt.comp continuous_subtype_val).subtype_mk _

theorem level_homeo (P : (family B).X.IdealSheafData) (z : ℂ) :
    IsHomeomorph (levelMap σ P z) := by
  have emb : IsEmbedding (levelMap σ P z) :=
    IsEmbedding.of_comp (levelMap σ P z).continuous continuous_subtype_val
      ((incl P).isEmbedding_pt.comp IsEmbedding.subtypeVal)
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨emb,?_⟩
  intro x
  obtain ⟨v,hv⟩ := (total_hit P _).mpr x.property.1
  have e : (total P).π.pt v = point σ z := by
    rw [← ((family B).closedImm P).over,pt_comp]
    change (family B).π.pt ((incl P).pt v) = _
    rw [hv]
    exact x.property.2
  exact ⟨⟨v,e⟩,Subtype.ext hv⟩

variable {V : Set ℂ} (sub : U ⊆ V)
def readMap (ne : 1 ∉ U) (sub : U ⊆ V) : C(clock σ a ⁻¹' U,area σ B P V) where
  toFun x := ⟨(incl P).pt (back σ a ne x).val,(total_hit P _).mp (mem_range_self ..),
    _,sub x.property,by
    rw [← pt_comp,show incl P ≫ (family B).π = (total P).π from ((family B).closedImm P).over]
    exact ticking σ a ne x⟩
  continuous_toFun := ((incl P).continuous_pt.comp
    (continuous_subtype_val.comp (back_emb σ a ne).continuous)).subtype_mk _

theorem read_comm {z : ℂ} (hz : z ∈ U) (hn : z ≠ 1) :
    ((readMap σ a ne sub).comp (inc (place hz (clock σ a)))).comp
      (fiber_slice σ a z hn).chartMap = (stage σ B P (sub hz)).comp (levelMap σ P z) := by
  apply ContinuousMap.ext
  intro x
  let v := inc (place hz (clock σ a)) ((fiber_slice σ a z hn).chartMap x)
  have e : back σ a ne v = insertAt σ z x := by
    apply (a.isOpenEmbedding_an _).injective
    rw [back_val]
    exact (fiber_slice σ a z hn).read x
  exact Subtype.ext (congrArg (fun y : (forget (total P)).pt (Sp.pt σ) => (incl P).pt y.val) e)

theorem from_detection {δ : ℝ} {d : ℕ} {E : Set (W.pt (Sp.pt σ))}
    (hd : Detection (clock σ a) E δ d) (n : 1 ∉ ball (0:ℂ) δ) (i : ball (0:ℂ) δ ⊆ V) :
    ∃ z ∈ V, z ≠ 0 ∧ ∀ (h : z ∈ V) (h₀ : (0:ℂ) ∈ V)
      (c : cohom ℚ (area σ B P V) d), pullH ℚ (stage σ B P h) d c = 0 →
        pullH ℚ (stage σ B P h₀) d c = 0 := by
  obtain ⟨z,nz,hz,inj⟩ := hd.exists_fiber
  refine ⟨z,i hz,nz,fun _ _ c hc => ?_⟩
  have hn : z ≠ 1 := fun e => n (e ▸ hz)
  have h₀ := mem_ball_self (x := (0:ℂ)) hd.pos
  have h : pullH ℚ (readMap σ a n i) d c = 0 := by
    apply inj
    apply (fiber_slice σ a z hn).abs d |>.injective
    rw [map_zero,map_zero,← pullH_comp_apply ℚ (readMap σ a n i),← pullH_comp_apply,
      read_comm σ a n i hz hn,pullH_comp_apply,hc,map_zero]
  apply (pullH_bijective ℚ _ (level_homeo σ P 0) d).injective
  rw [map_zero,← pullH_comp_apply,← read_comm σ a n i h₀ zero_ne_one,
    pullH_comp_apply,pullH_comp_apply,h,map_zero,map_zero]

#print axioms from_detection
end
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
