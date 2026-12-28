module
public import Bridge.KernelGlobal
public import Bridge.KernelMove
/-! Read the finite parameter on an arbitrary compactification.
Only neighborhoods excluding 1 are used, where it is continuous. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Topology Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Disk.Nearby
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K[X]} {W : SchFT K}
    (a : forget Y ⟶ W) [IsOpenImmersion a.hom]

abbrev point (z : ℂ) : (Sp K[X]).pt ℂ := Sp.pt (eval₂RingHom s z)
theorem cont_point : Continuous (point s) := by
  apply Sp.continuous_pt
  intro p
  simp only [coe_eval₂RingHom,← Polynomial.eval_map]
  exact (p.map s).continuous

def param (x : (forget Y).pt (Sp.pt s)) : ℂ := (Y.π.pt x.val).toRingHom X

theorem cont_param : Continuous (param (Y := Y) s) :=
  (Sp.continuous_toRingHom_apply _ _).comp (Y.π.continuous_pt.comp continuous_subtype_val)

theorem read_param (x : (forget Y).pt (Sp.pt s)) :
    Y.π.pt x.val = point s (param s x) := by
  have e : (Sp.map (Polynomial.C : K →+* K[X])).pt (Y.π.pt x.val) = Sp.pt s := x.property
  rw [Sp.map_pt] at e
  have c := congrArg Scheme.pt.toRingHom e
  rw [Sp.toRingHom_pt,Sp.toRingHom_pt] at c
  apply Function.LeftInverse.injective Sp.pt_toRingHom
  rw [point,Sp.toRingHom_pt]
  ext r
  · rw [c,RingHom.comp_apply,coe_eval₂RingHom,eval₂_C]
  · rw [coe_eval₂RingHom,eval₂_X]
    rfl

def clock : W.pt (Sp.pt s) → ℂ :=
  Function.extend (a.an (Sp.pt s)) (param s) (fun _ => 1)

theorem clock_an (x : (forget Y).pt (Sp.pt s)) :
    clock s a (a.an (Sp.pt s) x) = param s x :=
  (a.isOpenEmbedding_an (Sp.pt s)).injective.extend_apply _ _ _

omit [IsOpenImmersion a.hom] in
theorem inside {x : W.pt (Sp.pt s)} (h : clock s a x ≠ 1) : x ∈ range (a.an (Sp.pt s)) := by
  by_contra ne
  exact h (Function.extend_apply' _ _ _ ne)

theorem clock_open {U : Set ℂ} (o : IsOpen U) (ne : 1 ∉ U) :
    IsOpen (clock s a ⁻¹' U) := by
  have e : clock s a ⁻¹' U = a.an (Sp.pt s) '' (param s ⁻¹' U) := by
    ext x
    constructor
    · intro (hx : clock s a x ∈ U)
      obtain ⟨y,rfl⟩ := inside s a (fun h => ne (h ▸ hx))
      rw [clock_an] at hx
      exact ⟨y,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      change clock s a _ ∈ U
      rwa [clock_an]
  rw [e]
  exact (a.isOpenEmbedding_an _).isOpenMap _ (o.preimage (cont_param s))

variable {U : Set ℂ} (ne : 1 ∉ U)
def back (ne : 1 ∉ U) : (clock s a ⁻¹' U) → (forget Y).pt (Sp.pt s) :=
  (a.isOpenEmbedding_an (Sp.pt s)).isEmbedding.toHomeomorph.symm ∘
    Set.inclusion (show clock s a ⁻¹' U ⊆ range (a.an (Sp.pt s)) from
      fun x hx => inside s a (fun h => ne (h ▸ (show clock s a x ∈ U from hx))))

theorem back_emb : IsEmbedding (back s a ne) :=
  (a.isOpenEmbedding_an (Sp.pt s)).isEmbedding.toHomeomorph.symm.isEmbedding.comp (.inclusion _)

theorem back_val (x : clock s a ⁻¹' U) : a.an (Sp.pt s) (back s a ne x) = x.val :=
  congrArg Subtype.val ((a.isOpenEmbedding_an (Sp.pt s)).isEmbedding.toHomeomorph.apply_symm_apply
    (⟨x.val,inside s a (fun h => ne (h ▸ (show clock s a x.val ∈ U from x.property)))⟩))

abbrev tick (x : clock s a ⁻¹' U) : U := ⟨_,x.property⟩

theorem ticking (x : clock s a ⁻¹' U) :
    Y.π.pt (back s a ne x).val = point s (tick s a x).val := by
  rw [read_param,← clock_an s a,back_val]

theorem clock_square :
    TopCart (fun x => (back s a ne x).val) (tick s a (U := U)) Y.π.pt
      (fun z => point s z.val) := by
  refine ⟨ticking s a ne,?_,?_,Y.π.continuous_pt,(cont_point s).comp continuous_subtype_val⟩
  · have c : Continuous (tick s a (U := U)) := by
      apply IsEmbedding.subtypeVal.continuous_iff.mpr
      have e : Subtype.val ∘ tick s a (U := U) = param s ∘ back s a ne := by
        funext x
        exact (congrArg (clock s a) (back_val s a ne x)).symm.trans (clock_an s a _)
      rw [e]
      exact (cont_param s).comp (back_emb s a ne).continuous
    have em := IsEmbedding.subtypeVal.comp (back_emb s a ne)
    exact IsEmbedding.of_comp (em.continuous.prodMk c) continuous_fst em
  · intro y z h
    have hy : (forget Y).π.pt y = Sp.pt s := by
      change (Sp.map (Polynomial.C : K →+* K[X])).pt (Y.π.pt y) = _
      rw [h,point,Sp.map_pt,Sp.toRingHom_pt]
      exact congrArg Sp.pt (RingHom.ext fun r => eval₂_C _ _)
    let v : (forget Y).pt (Sp.pt s) := ⟨y,hy⟩
    have ev : clock s a (a.an (Sp.pt s) v) = z.val := by
      rw [clock_an]
      change (Y.π.pt y).toRingHom X = _
      rw [h,point,Sp.toRingHom_pt,coe_eval₂RingHom,eval₂_X]
    let x : clock s a ⁻¹' U := ⟨_,show clock s a (a.an (Sp.pt s) v) ∈ U from ev.symm ▸ z.property⟩
    have eq : back s a ne x = v := (a.isOpenEmbedding_an _).injective (back_val s a ne x)
    exact ⟨x,congrArg Subtype.val eq,Subtype.ext ev⟩

#print axioms clock_square
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
