module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions

/-! Compare the total graded complex and the integer-indexed cochain complex.
This comparison concerns the grading conventions. It applies to cubical
cochains without identifying them with simplicial singular cochains. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open CategoryTheory

variable {A B C : DG} {i j : ℤ}

def degreeDiff (A : DG) (h : i + 1 = j) : A.slice i →+ A.slice j where
  toFun x := ⟨A.d x.val, ((DG.mem_slice.mp x.property).d.cast h)⟩
  map_zero' := Subtype.ext (map_zero A.d)
  map_add' x y := Subtype.ext (map_add A.d x.val y.val)

/-- Present a Plate differential graded abelian group as a complex indexed
by the integers in the Transcendence API. -/
def degree (A : DG) : Cx where
  E i := AddCommGrpCat.of (A.slice i)
  d h := degreeDiff A h
  d_d _ _ x := Subtype.ext (A.d_d x.val)

/-- Functorial action of degree-zero chain maps. -/
def degreeMap (f : A.Hom B) : (degree A).Hom (degree B) where
  f i := f.slice i
  comm _ _ := Subtype.ext (f.d_apply₀ _)

@[simp] theorem degreeMap_id (A : DG) : degreeMap A.id = Cx.Hom.id (degree A) :=
  Cx.Hom.ext fun _ _ => rfl

@[simp] theorem degreeMap_comp (g : B.Hom C) (f : A.Hom B) :
    degreeMap (g.comp f) = (degreeMap g).comp (degreeMap f) :=
  Cx.Hom.ext fun _ _ => rfl

/-- Read a homogeneous term back in the total graded group. -/
def term (A : DG) (i : ℤ) : (degree A).E i →+ A :=
  (A.slice i).subtype

theorem term_deg (x : (degree A).E i) : A.Deg i (term A i x) :=
  (show A.slice i from x).property

theorem degree_cycle {x : (degree A).E i} :
    (degree A).Cycle x ↔ A.Cycle (term A i x) :=
  ⟨fun h => congrArg (term A (i+1)) h, fun h => Subtype.ext h⟩

theorem degree_boundary {x : (degree A).E i} :
    (degree A).Bdry x ↔ A.Boundary (term A i x) := by
  rw [Cx.bdry_iff (sub_add_cancel i 1)]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨term A (i-1) y, rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨(⟨A.part (i-1) y, A.deg_part _ _⟩ : A.slice (i-1)), Subtype.ext ?_⟩
    change A.d (A.part (i-1) y) = term A i x
    rw [A.d_part, sub_add_cancel, hy, (term_deg x).eq]

open Classical in
def classOf (A : DG) (i : ℤ) (x : (degree A).E i) : A.Hi i :=
  if h : (degree A).Cycle x then
    ⟨A.cl _ (degree_cycle.mp h), (term_deg x).cl _⟩
  else 0

theorem classOf_val {x : (degree A).E i} (hx : (degree A).Cycle x) :
    (classOf A i x).val = A.cl _ (degree_cycle.mp hx) := by
  rw [classOf, dite_eq_left hx]

def degreeClass (A : DG) (i : ℤ) : (degree A).H i →+ A.Hi i :=
  (degree A).desc (classOf A i)
    (by
      intro x y hx hy
      apply Subtype.ext
      change (classOf A i (x+y)).val = (classOf A i x).val + (classOf A i y).val
      rw [classOf_val (hx.add hy), classOf_val hx, classOf_val hy, ← DG.cl_add]
      exact DG.cl_congr (map_add _ _ _))
    (by
      intro x hx
      apply Subtype.ext
      rw [classOf_val hx.cycle]
      exact (DG.cl_eq_zero _).mpr (degree_boundary.mp hx))

theorem degreeClass_cl {x : (degree A).E i} (hx : (degree A).Cycle x) :
    (degreeClass A i ((degree A).cl x)).val = A.cl _ (degree_cycle.mp hx) := by
  rw [degreeClass, Cx.desc_cl _ _ _ hx, classOf_val hx]

theorem degreeClass_bijective (A : DG) (i : ℤ) : Function.Bijective (degreeClass A i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := (degree A).cl_surj a
    apply (Cx.cl_eq_zero hx).mpr
    apply degree_boundary.mpr
    apply (DG.cl_eq_zero (degree_cycle.mp hx)).mp
    rw [← degreeClass_cl hx, ha]
    rfl
  · intro a
    obtain ⟨x, hx, dx, e⟩ := (DG.mem_slice.mp a.property).exists_cl
    let y : (degree A).E i := (⟨x, dx⟩ : A.slice i)
    refine ⟨(degree A).cl y, Subtype.ext ?_⟩
    rw [degreeClass_cl (degree_cycle.mpr (show A.Cycle (term A i y) from hx))]
    exact e

/-- Canonical degree-by-degree cohomology identification. -/
def degreeEquiv (A : DG) (i : ℤ) : (degree A).H i ≃+ A.Hi i :=
  AddEquiv.ofBijective (degreeClass A i) (degreeClass_bijective A i)

theorem degree_natural (f : A.Hom B) (i : ℤ) (u : (degree A).H i) :
    degreeEquiv B i ((degreeMap f).H i u) = f.Hi i (degreeEquiv A i u) := by
  obtain ⟨x, hx, rfl⟩ := (degree A).cl_surj u
  apply Subtype.ext
  rw [Cx.Hom.H_cl _ hx]
  change (degreeClass B i _).val = f.H (degreeClass A i ((degree A).cl x)).val
  rw [degreeClass_cl (hx.map _), degreeClass_cl hx, f.H_cl]
  rfl

/-- Quasi-isomorphisms are preserved and reflected by slicing. -/
theorem degree_qiso_iff (f : A.Hom B) : (degreeMap f).Qiso ↔ f.QI := by
  rw [DG.Hom.qi_iff_Hi]
  apply forall_congr'
  intro i
  have he : degreeEquiv B i ∘ (degreeMap f).H i = f.Hi i ∘ degreeEquiv A i :=
    funext (degree_natural f i)
  rw [← Function.Bijective.of_comp_iff' (degreeEquiv B i).bijective ((degreeMap f).H i), he,
    Function.Bijective.of_comp_iff (f.Hi i) (degreeEquiv A i).bijective]

theorem degree_isGE (h : A.GE i) : (degree A).IsGE i :=
  fun _ hj => ⟨fun x y => Subtype.ext
    ((h hj (term_deg x)).trans (h hj (term_deg y)).symm)⟩

theorem degree_boundedBelow (h : A.BddBelow) : (degree A).BoundedBelow := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, degree_isGE hn⟩

section Scalars
variable {K : Type} [CommRing K] [Module K A] [A.Linear K]

instance degreeScalar : (degree A).Scalar K where
  inst i := (inferInstance : Module K (A.slice i))
  d_smul _ r _ := Subtype.ext (A.d_smul r _)

theorem degreeMap_linear [Module K B] [B.Linear K] {f : A.Hom B} (hf : f.Linear K) :
    (degreeMap f).Linear K := fun _ r _ => Subtype.ext (hf.map_smul r _)

theorem degree_smul (r : K) (u : (degree A).H i) :
    degreeEquiv A i (r • u) = r • degreeEquiv A i u := by
  obtain ⟨x, hx, rfl⟩ := (degree A).cl_surj u
  rw [← Cx.cl_smul r hx]
  apply Subtype.ext
  change (degreeClass A i _).val = r • (degreeClass A i _).val
  rw [degreeClass_cl (hx.smul r), degreeClass_cl hx, ← DG.cl_smul]
  rfl

/-- The cohomology comparison is linear for every compatible scalar action. -/
def degreeLinear (K : Type) [CommRing K] (A : DG) [Module K A] [A.Linear K] (i : ℤ) :
    (degree A).H i ≃ₗ[K] A.Hi i :=
  { degreeEquiv A i with
    map_smul' := degree_smul }

end Scalars
end AbsoluteHodge.Bridge
