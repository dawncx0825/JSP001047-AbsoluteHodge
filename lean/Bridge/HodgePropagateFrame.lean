module
public import Bridge.HodgePropagateSlice

/-! Flat complex coordinates and real analytic extension of both cuts. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {U : Set ℂ} {X : QP R} (hX : X.Proj)
  (σ : Param R U) (n p : ℤ)

def Varies (X : QP R) (σ : Param R U) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ∀ w : U, X.B (σ w) ℂ →ₗ[ℂ] E)
    (_ : ∀ a b (q : Path a b) x, L b (X.motion σ ℂ q x) = L a x)
    (z : U) (p : ℤ) v, v ∈ L z '' ((X.scene (σ z)).step p) →
      ∃ f : ℂ → E, f z = v ∧ AnalyticAt ℂ f (z:ℂ) ∧
        ∀ᶠ w : U in 𝓝 z, f w ∈ L w '' ((X.scene (σ w)).step p)

local notation "T" => hX.woven.threaded σ

def shift {a b : U} (q : PathQ a b) :
    (X.B (σ a) ℂ).slice n ≃ₗ[ℂ] (X.B (σ b) ℂ).slice n :=
  LinearEquiv.ofBijective
    (show (X.B (σ a) ℂ).slice n →ₗ[ℂ] (X.B (σ b) ℂ).slice n from
      { toFun := ((T).motionQ ℂ q).slice n
        map_add' := map_add _
        map_smul' := fun t x => Subtype.ext (((T).motionQ_linear ℂ ℂ q).map_smul t x.val) })
    (((T).motionQ ℂ q).bijective_iff_slice.mp ((T).motionQ_bijective ℂ q) n)

theorem shift_conj {a b : U} (q : PathQ a b) (x) :
    shift hX σ n q (conjugate X (σ a) n x) =
      conjugate X (σ b) n (shift hX σ n q x) :=
  Subtype.ext ((T).motionQ_bCoeff q (starRingEnd ℂ).toAddMonoidHom x.val)

variable [SimplyConnectedSpace U] (z : U)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : (X.B (σ z) ℂ).slice n ≃ₗ[ℂ] E)

def frame (w : U) : (X.B (σ w) ℂ).slice n ≃ₗ[ℂ] E :=
  (shift hX σ n (PathQ.some w z)).trans e

def coord (w : U) : X.B (σ w) ℂ →ₗ[ℂ] E :=
  (frame hX σ n z e w).toLinearMap.comp (grade X (σ w) n)

theorem parallel (a b : U) (q : Path a b) (x) :
    coord hX σ n z e b (X.motion σ ℂ q x) = coord hX σ n z e a x := by
  apply congrArg e
  apply Subtype.ext
  let t := (T).transport ℂ
  change t.along (PathQ.some b z) ((X.B (σ b) ℂ).part n (X.motion σ ℂ q x)) =
    t.along (PathQ.some a z) ((X.B (σ a) ℂ).part n x)
  rw [DG.Hom.part_apply₀]
  exact ((t.along_trans (.mk q) (PathQ.some b z) _).symm.trans (t.trivial.along_eq _ _ _))

def first (w : U) : Submodule ℝ E :=
  ((cutF X (σ w) n p).map (frame hX σ n z e w).toLinearMap).restrictScalars ℝ

def second (w : U) : Submodule ℝ E :=
  ((cutG X (σ w) n p).map (frame hX σ n z e w).toLinearMap).restrictScalars ℝ

theorem pair (w : U) :
    IsCompl (first hX σ n p z e w) (second hX σ n (n+1-p) z e w) := by
  have H := Submodule.isCompl_map (frame hX σ n z e w) (opposed X (σ w) n p hX)
  constructor
  · exact Submodule.disjoint_def.mpr (fun v hv hw => Submodule.disjoint_def.mp H.disjoint v hv hw)
  · rw [codisjoint_iff,eq_top_iff]
    intro v _
    have h := (eq_top_iff.mp H.sup_eq_top) (Submodule.mem_top (x := v))
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨a,ha,b,hb,e⟩

theorem coord_first (w : U) (x) :
    coord hX σ n z e w x ∈ first hX σ n p z e w ↔
      (X.B (σ w) ℂ).part n x ∈ (X.MH (σ w)).F p := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hy' : y = grade X (σ w) n x := (frame hX σ n z e w).injective he
    rwa [hy'] at hy
  · exact fun h => ⟨grade X (σ w) n x, h, rfl⟩

theorem first_eq (w : U) (v : E) :
    v ∈ first hX σ n p z e w ↔
      v ∈ coord hX σ n z e w '' ((X.scene (σ w)).step p) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.val,(step_iff _ _ _ hX _).mpr hx,?_⟩
    exact congrArg (frame hX σ n z e w) (Subtype.ext ((DG.mem_slice.mp x.property).eq))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨grade X (σ w) n x,grade_cut X _ _ _ hX x hx,rfl⟩

theorem first_extend (hv : Varies X σ) (v) (h : v ∈ first hX σ n p z e z) :
    ∃ f : ℂ → E, f z = v ∧ AnalyticAt ℝ f (z:ℂ) ∧
      ∀ᶠ w : U in 𝓝 z, f w ∈ first hX σ n p z e w := by
  obtain ⟨f,a,b,c⟩ := hv _ (parallel hX σ n z e) z p v ((first_eq hX σ n p z e z v).mp h)
  exact ⟨f,a,b.restrictScalars,c.mono fun w hw => (first_eq hX σ n p z e w _).mpr hw⟩

end AbsoluteHodge.Bridge.Disk
