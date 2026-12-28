module
public import Bridge.GateMember
/-! Large open conditions on the entire coefficient matrix can
be met by coefficients from an infinite subring. Adapted from
OrbitRealBertiniRows. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle
variable {R 𝕜 : Type} [CommRing R] [Infinite R] [Field 𝕜] (φ : R →+* 𝕜) (inj : Function.Injective φ)
include inj
variable {X : Scheme.{0}} {f : X ⟶ Sp 𝕜}
    {κ ι : Type} {D : κ → X.IdealSheafData}


variable {η : ι → Type} [∀ i, Fintype (η i)] (f)
    (s : ∀ i, η i → X.Raw)


variable [QuasiCompact f] {L : ι → X.Line}

theorem subring_partial (h : f.SNC D)
    (hs : ∀ i j, (L i).Reg (s i j)) (hj : ∀ i x, f.JetSeparatesAt x (s i))
    (p : MvPolynomial (Σ i, η i) 𝕜) (hp : p ≠ 0) (U : Finset ι) :
    ∃ c, ∃ W : ι → X.IdealSheafData, MvPolynomial.eval c p ≠ 0 ∧ (∀ j, c j ∈ range φ) ∧
      f.SNC (Sum.elim D (fun j : U => W j)) ∧
      ∀ i ∈ U, ∀ x, (W i).stalk x = Ideal.span {row f s c i x} := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨c,hc⟩ := choose_coefficients φ inj (eventually_eval_ne_zero hp)
    refine ⟨φ ∘ c,fun _ => ⊥,hc,fun j => ⟨_,rfl⟩,?_,by simp⟩
    let e : κ ⊕ ↥(∅ : Finset ι) → κ := Sum.elim id isEmptyElim
    have he : Function.Injective e := by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl h
      · exact isEmptyElim j
      · exact isEmptyElim i
      · exact isEmptyElim i
    convert h.restrict he using 1
    funext j
    rcases j with (j|j)
    · rfl
    · exact isEmptyElim j
  | @insert i U hi ih =>
    obtain ⟨c,W,hc,cr,hw,hgen⟩ := ih
    obtain ⟨a,ha,I,hI,h'⟩ := choose_coefficients φ inj ((retain c i p hc).and
      (hw.bertini (reg_zero _) (hs i) (hj i)))
    refine ⟨restore c i (φ ∘ a), Function.update W i I,ha,?_,Disk.Layers.append h',?_⟩
    · rintro ⟨j,r⟩
      by_cases e : j = i
      · subst j; rw [restore_row]; exact ⟨_,rfl⟩
      · rw [restore_other _ _ _ e]; exact cr _
    intro j hj0 x
    obtain rfl|hj' := Finset.mem_insert.mp hj0
    · simpa only [Function.update_self,zero_add,row,restore_row] using hI x
    · have ne : j ≠ i := by rintro rfl; exact hi hj'
      rw [Function.update_of_ne ne,hgen j hj' x]
      simp only [row,restore_other _ _ _ ne]

theorem subring_rows [Fintype ι] (h : f.SNC D)
    (hs : ∀ i j, (L i).Reg (s i j)) (hj : ∀ i x, f.JetSeparatesAt x (s i))
    {Q : ((Σ i, η i) → 𝕜) → Prop} (hq : ∀ᶠ c in generalCoefficients (Σ i, η i) 𝕜, Q c) :
    ∃ c : (Σ i, η i) → R, ∃ W : ι → X.IdealSheafData, Q (φ ∘ c) ∧ f.SNC (Sum.elim D W) ∧
      ∀ i x, (W i).stalk x = Ideal.span {row f s (φ ∘ c) i x} := by
  obtain ⟨p,hp,hq⟩ := eventually_generalCoefficients.mp hq
  obtain ⟨c,W,hc,cr,hw,hgen⟩ := subring_partial φ inj f s h hs hj p hp Finset.univ
  choose u hu using cr
  have : φ ∘ u = c := funext hu
  subst c
  refine ⟨u,W,hq _ hc,?_,fun i => hgen _ (Finset.mem_univ i)⟩
  let a : ι → ↥(Finset.univ : Finset ι) := fun i => ⟨i,Finset.mem_univ i⟩
  have ha : Function.Injective a := fun _ _ e => congrArg Subtype.val e
  convert hw.restrict (e := Sum.map (id : κ → κ) a)
    (Sum.map_injective.mpr ⟨Function.injective_id,ha⟩) using 1
  funext j
  cases j <;> rfl


#print axioms subring_rows
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
