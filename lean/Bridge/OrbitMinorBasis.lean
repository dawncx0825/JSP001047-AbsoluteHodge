module
public import Bridge.OrbitMinorCert

/-! Complete a prescribed row to a low integral basis over the field.
The other rows are actual columns of the arithmetic certificate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitMinor
open Matrix Module Filter Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
local notation "Z" => ℤ_[2]
local notation "F" => ℚ_[2]
variable {n I : Type} [Fintype n] {q : ℕ}

omit [Fintype n] in
private lemma anchored [NeZero q] [Finite I] (v : I → n → F) (i : I) (hi : v i ≠ 0)
    (hr : finrank F (Submodule.span F (Set.range v)) = q) :
    ∃ u : Fin q → I, u 0 = i ∧
      Submodule.span F (Set.range (v ∘ u)) = Submodule.span F (Set.range v) := by
  classical
  have h : LinearIndepOn F v {i} := (linearIndepOn_singleton_iff F).mpr hi
  have ht : ({i} : Set I) ⊆ Set.univ := Set.subset_univ _
  let S := h.extend ht
  let v' : S → n → F := S.domRestrict v
  have h' : LinearIndependent F v' := (h.linearIndepOn_extend ht).linearIndependent
  have he : Submodule.span F (Set.range v') = Submodule.span F (Set.range v) := by
    rw [show Set.range v' = v '' S from Set.range_domRestrict v S,
      h.span_image_extend_eq_span_image ht,Set.image_univ]
  let : Fintype S := Fintype.ofFinite S
  have hc : Fintype.card S = q := by rw [← finrank_span_eq_card h',he,hr]
  let t := Fintype.equivFinOfCardEq hc
  let j : S := ⟨i,h.subset_extend ht (Set.mem_singleton i)⟩
  let b := (Equiv.swap 0 (t j)).trans t.symm
  have hb : b 0 = j := by simp [b]
  refine ⟨fun k => (b k).val,?_,?_⟩
  · exact congrArg Subtype.val hb
  · exact (congrArg (Submodule.span F) (b.surjective.range_comp v')).trans he

/-- An actual integer minor, hence valid after every characteristic-zero extension. -/
def Full (B : Matrix (Fin q) n ℤ) : Prop :=
  ∃ a : Fin q → n, (B.submatrix id a).det ≠ 0

theorem Full.of_dyadic {B : Matrix (Fin q) n ℤ}
    (hr : (B.map (Int.cast : ℤ → F)).rank = q) : Full B := by
  let A := B.map (Int.cast : ℤ → F)
  have hh : Submodule.span F (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols,finrank_pi,Fintype.card_fin]
    exact hr
  obtain ⟨κ,f,hi,hf,hl⟩ := exists_linearIndependent' F A.col
  let : Finite κ := Finite.of_injective f hi
  let : Fintype κ := Fintype.ofFinite κ
  have hd : Fintype.card κ = q := by
    rw [← finrank_eq_card_basis (Basis.mk hl (hf.trans hh).ge),finrank_pi,Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq hd).symm
  let a := f ∘ g
  have hu : IsUnit (A.submatrix id a).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (A.submatrix id a).mulVecLin
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin,show (A.submatrix id a).col = (A.col ∘ f) ∘ g from rfl,
      g.surjective.range_comp,hf,hh]
  have hd' : ((B.submatrix id a).det : F) = (A.submatrix id a).det :=
    (Int.castRingHom F).map_det _
  exact ⟨a,Int.cast_ne_zero.mp (hd'.symm ▸ hu.ne_zero)⟩

theorem Full.rank {B : Matrix (Fin q) n ℤ} (h : Full B) (K : Type) [Field K] [CharZero K] :
    (B.map (Int.cast : ℤ → K)).rank = q := by
  obtain ⟨a,ha⟩ := h
  let A := B.map (Int.cast : ℤ → K)
  have hd : ((B.submatrix id a).det : K) = (A.submatrix id a).det :=
    (Int.castRingHom K).map_det _
  have hu : IsUnit (A.submatrix id a) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hd ▸ Int.cast_ne_zero.mpr ha))
  have h₀ := A.rank_submatrix_le id a
  rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at h₀
  exact le_antisymm (by simpa using A.rank_le_card_height) h₀

def addMark (e : n → ℤ) (C : Matrix n n ℤ) : Option n → n → ℤ
  | none => e
  | some j => C.col j

variable [NeZero q]

structure PacketRows (X : Set (n → F)) (e : n → ℤ) (B : Matrix (Fin q) n ℤ) : Prop where
  first : B 0 = e
  full : Full B
  inner (i : Fin q) : (fun j => (B i j : F)) ∈ Submodule.span Z X
  field : Submodule.span F (Set.range fun i j => (B i j : F)) = Submodule.span F X

theorem complete {e : n → ℤ} (he : e ≠ 0) {C : Matrix n n ℤ} {X : Set (n → F)}
    (heX : (fun j => (e j : F)) ∈ X)
    (hc : ∀ i, (fun j => (C j i : F)) ∈ Submodule.span Z X)
    (hs : Submodule.span F (Set.range fun i j => (C j i : F)) = Submodule.span F X)
    (hr : finrank F (Submodule.span F X) = q) :
    ∃ u : Fin q → Option n, PacketRows X e (of (addMark e C ∘ u)) := by
  let v := fun (i : Option n) j => (addMark e C i j : F)
  have hv : v none ≠ 0 := by
    intro h
    exact he (funext fun j => Int.cast_injective (α := F) (by
      rw [Pi.zero_apply,Int.cast_zero];exact congrFun h j))
  have ht : Set.range v = insert (fun j => (e j : F)) (Set.range fun i j => (C j i : F)) := by
    ext x
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩
  have hv' : Submodule.span F (Set.range v) = Submodule.span F X := by
    rw [ht,Submodule.span_insert_eq_span]
    · exact hs
    · rw [hs]; exact Submodule.subset_span heX
  obtain ⟨u,hu,hs'⟩ := anchored v none hv (q := q) (by rw [hv',hr])
  refine ⟨u,?_,Full.of_dyadic ?_,?_,hs'.trans hv'⟩
  · change addMark e C (u 0) = _
    rw [hu];rfl
  · rw [Matrix.rank_eq_finrank_span_row]
    exact (congrArg (fun S : Submodule F (n → F) => finrank F S) (hs'.trans hv')).trans hr
  · intro i
    change (fun j => (addMark e C (u i) j : F)) ∈ _
    cases u i with
    | none => exact Submodule.subset_span heX
    | some b => exact hc b

end AbsoluteHodge.Bridge.OrbitMinor
