module
public import Bridge.OrbitRealPolar

/-! Add a one-dimensional trivial summand orthogonally. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence MumfordTate.Spec

variable {I : Type} [Fintype I] [DecidableEq I] {B : Pairing I} {F : Filtration I}
    {G : Filtration (Option I)}

def extendQ (B : Pairing I) : Mat (Option I)
  | none,none => 1
  | some i,some j => B.Q i j
  | _,_ => 0

theorem extendQ_head (x : Option I → ℂ) :
    (extendQ B *ᵥ x) none = x none := by
  simp [mulVec,dotProduct,Fintype.sum_option,extendQ]

theorem extendQ_tail (x : Option I → ℂ) :
    (extendQ B *ᵥ x) ∘ some = B.Q *ᵥ (x ∘ some) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_option,extendQ]

def unitPairing (B : Pairing I) : Pairing (Option I) where
  Q := extendQ B
  herm := by
    apply IsHermitian.ext
    rintro (_|i) (_|j)
    · exact star_one _
    · exact star_zero _
    · exact star_zero _
    · exact congrFun (congrFun B.herm.eq i) j
  isUnit := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y h
    funext i
    cases i with
    | none => simpa only [extendQ_head] using congrFun h none
    | some j =>
      have he := congrArg (fun z => z ∘ some) h
      rw [extendQ_tail,extendQ_tail] at he
      exact congrFun (mulVec_injective_of_isUnit B.isUnit he) j
  L := B.L

theorem unit_dot (x y : Option I → ℂ) :
    x ⬝ᵥ (unitPairing B).Q *ᵥ y =
      x none * y none + (x ∘ some) ⬝ᵥ B.Q *ᵥ (y ∘ some) := by
  change x ⬝ᵥ extendQ B *ᵥ y = _
  rw [← extendQ_tail]
  simp only [dotProduct,Fintype.sum_option,extendQ_head,Function.comp_apply]

def withHead (z : ℂ) (x : I → ℂ) : Option I → ℂ
  | none => z
  | some i => x i

omit [DecidableEq I] [Fintype I] in
theorem noHead {x : Option I → ℂ} (hz : x none = 0) (hs : x ∘ some = 0) : x = 0 := by
  funext i
  cases i with
  | none => exact hz
  | some i => exact congrFun hs i

def WithUnit (F : Filtration I) (G : Filtration (Option I)) : Prop :=
  ∀ j x, x ∈ G j ↔ (0 < j → x none = 0) ∧ (x ∘ some) ∈ F j

omit [DecidableEq I] [Fintype I] in
theorem unit_compl (h : WithUnit F G) (j : ℤ)
    (hf : IsCompl (F j) ((F (1-j)).comap (starLinearEquiv ℂ).toLinearMap)) :
    IsCompl (G j) ((G (1-j)).comap (starLinearEquiv ℂ).toLinearMap) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    obtain ⟨hx,hx'⟩ := (h j x).mp hx
    obtain ⟨hy,hy'⟩ := (h (1-j) (star x)).mp hy
    apply noHead _ (Submodule.disjoint_def.mp hf.disjoint _ hx' hy')
    by_cases hj : 0 < j
    · exact hx hj
    · simpa using hy (by omega)
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨u,hu,v,hv,he⟩ :=
      Submodule.mem_sup.mp (hf.sup_eq_top.ge (Submodule.mem_top (x := x ∘ some)))
    refine Submodule.mem_sup.mpr ⟨withHead (if 0 < j then 0 else x none) u,
      (h j _).mpr ⟨fun hj => ite_eq_left hj,hu⟩,
      withHead (if 0 < j then x none else 0) v, (h (1-j) (star _)).mpr ⟨?_,hv⟩,?_⟩
    · intro hj
      simp [withHead,show ¬ 0 < j by omega]
    · funext i
      cases i with
      | none => by_cases hj : 0 < j <;> simp [withHead,hj]
      | some i => exact congrFun he i

theorem unit_pos (h : WithUnit F G) (hf : B.Pure F) (j : ℤ)
    (x : Option I → ℂ) (hn : x ≠ 0) (hx : x ∈ G j) (hy : star x ∈ G (-j)) :
    0 < (-1 : ℝ)^j * (star x ⬝ᵥ (unitPairing B).Q *ᵥ x).re := by
  obtain ⟨ha,hb⟩ := (h _ _).mp hx
  obtain ⟨hc,hd⟩ := (h _ _).mp hy
  rw [unit_dot,Complex.add_re,mul_add]
  have ht (h0 : x ∘ some ≠ 0) := hf.pos j (x ∘ some) h0 hb hd
  by_cases hz : x none = 0
  · have hs := ht fun e => hn (noHead hz e)
    rw [hz,mul_zero,Complex.zero_re,mul_zero,zero_add]
    exact hs
  have hj : j = 0 := by
    have hj₁ : ¬ 0 < j := fun e => hz (ha e)
    have hj₂ : ¬ 0 < -j := fun e => hz (by simpa using hc e)
    omega
  apply add_pos_of_pos_of_nonneg
  · rw [hj,zpow_zero,one_mul,Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,
      Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hz
  · by_cases he : x ∘ some = 0
    · rw [he,mulVec_zero,dotProduct_zero,Complex.zero_re,mul_zero]
    · exact (ht he).le

theorem unit_pure (h : WithUnit F G) (hf : B.Pure F) : (unitPairing B).Pure G := by
  refine ⟨?_,?_,?_,?_,fun j => unit_compl h j (hf.compl j),?_,unit_pos h hf⟩
  · apply IsSymm.ext
    rintro (_|i) (_|j) <;> first | rfl | exact congrFun (congrFun hf.symm.eq i) j
  · intro i j e x hx
    obtain ⟨h1,h2⟩ := (h _ _).mp hx
    exact (h _ _).mpr ⟨fun hi => h1 (hi.trans_le e),hf.anti e h2⟩
  · change G (-(B.L:ℤ)) = ⊤
    apply eq_top_iff.mpr
    intro x _
    rw [h,hf.top]
    exact ⟨fun hj => by omega,trivial⟩
  · change G (B.L+1) = ⊥
    apply eq_bot_iff.mpr
    intro x hx
    rw [h,hf.bot,Submodule.mem_bot] at hx
    exact noHead (hx.1 (by omega)) hx.2
  · intro j x y hx hy
    rw [unit_dot,hf.iso j _ _ ((h _ _).mp hx).2 ((h _ _).mp hy).2,add_zero]
    by_cases hj : 0 < j
    · rw [((h _ _).mp hx).1 hj,zero_mul]
    · rw [((h _ _).mp hy).1 (by omega),mul_zero]

end AbsoluteHodge.Bridge.Disk
