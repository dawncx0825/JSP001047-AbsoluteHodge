module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Relative
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.MixedTate.DA.GeomPoints
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamily

/-! # Relative frames in de Rham cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement

open AlgebraicGeometry CategoryTheory Function Module Filter
open scoped Topology

/-! ## Module lemma

Constant complex fiber dimensions (including the generic point).
We want local bases, with control over the vectors chosen. -/

section

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι : Type} {z : ι → V} {r : R}

abbrev SpansAfter (z : ι → V) (r : R) : Prop :=
  ∀ x : V, r • x ∈ Submodule.span R (Set.range z)

open TensorProduct

private lemma annihilator_via_dual [Module.Finite R V] (σ : R →+* ℂ)
    (h : ∀ f : V →ₛₗ[σ] ℂ, f = 0) :
    ∃ r, σ r ≠ 0 ∧ ∀ x : V, r • x = 0 := by
  let p : PrimeSpectrum R := ⟨RingHom.ker σ, RingHom.ker_isPrime σ⟩
  suffices p ∉ Module.support R V by
    obtain ⟨r,hr,hp⟩ := SetLike.not_le_iff_exists.mp
      (mt Module.mem_support_iff_of_finite.mpr this)
    exact ⟨r,hp,Module.mem_annihilator.mp hr⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let K := p.asIdeal.ResidueField
  let e : K →+* ℂ := Ideal.ResidueField.lift p.asIdeal σ le_rfl
    (fun _ h => isUnit_iff_ne_zero.mpr h)
  have comm (a : R) : e (algebraMap R K a) = σ a := Ideal.ResidueField.lift_algebraMap ..
  let b := Module.Free.chooseBasis K (K ⊗[R] V)
  have zero (x : V) : (1 : K) ⊗ₜ[R] x = 0 := by
    apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]
    apply_fun e
    · let l := ((b.coord i).restrictScalars R).comp (TensorProduct.mk R K V 1)
      let a : V →ₛₗ[σ] ℂ :=
        { toFun := fun y => e (l y)
          map_add' := by intros; simp
          map_smul' := by intro r y; rw [map_smul, Algebra.smul_def, map_mul, comm]; rfl }
      rw [map_zero]
      exact LinearMap.congr_fun (h a) x
    · exact e.injective
  rw [mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro x
  induction x with
  | add _ _ a b => rw [a,b,add_zero]
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', zero, smul_zero]

lemma spans_after {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite R V]
    {σ : R →+* ℂ} {f : V → W} (bc : IsBC σ f)
    (span : Submodule.span ℂ (Set.range (f ∘ z)) = ⊤) :
    ∃ r, σ r ≠ 0 ∧ SpansAfter z r := by
  let S := Submodule.span R (Set.range z)
  have h (l : V ⧸ S →ₛₗ[σ] ℂ) : l = 0 := by
    let a := l.comp S.mkQ
    have van : ⊤ ≤ LinearMap.ker (bc.lift a) := by
      rw [← span, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      have : S.mkQ (z i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i,rfl⟩)
      exact (bc.lift_apply a _).trans ((congrArg l this).trans (map_zero _))
    ext x
    exact (bc.lift_apply a x).symm.trans (van trivial)
  obtain ⟨r,hr,v⟩ := annihilator_via_dual σ h
  exact ⟨r,hr, fun x => (Submodule.Quotient.mk_eq_zero S).mp (v (S.mkQ x))⟩

variable {S W : Type} [CommRing S] [AddCommGroup W] [Module S W]

lemma SpansAfter.base (h : SpansAfter z r) {τ : R →+* S} {f : V → W}
    (bc : IsBC τ f) (hr : IsUnit (τ r)) :
    Submodule.span S (Set.range (f ∘ z)) = ⊤ := by
  let T := Submodule.span S (Set.range (f ∘ z))
  let := τ.toAlgebra
  have forward : ∀ v ∈ Submodule.span R (Set.range z), f v ∈ T := by
    intro v hv
    change bc.linearMap v ∈ T
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact T.add_mem h k
    | smul _ _ _ h => rw [LinearMap.map_smulₛₗ]; exact T.smul_mem _ h
  apply top_unique
  rw [← bc.span_range, Submodule.span_le]
  rintro _ ⟨v,rfl⟩
  have a := forward _ (h v)
  rw [bc.map_smul] at a
  exact (T.smul_mem_iff_of_isUnit hr).mp a

variable [Fintype ι]

structure After (z : ι → V) (r : R) : Prop where
  span : SpansAfter z r
  li : LinearIndependent R z

lemma After.base (h : After z r) {τ : R →+* S} {f : V → W}
    (bc : IsBC τ f) (u : IsUnit (τ r)) : ∃ b : Basis ι S W, ∀ i, f (z i) = b i := by
  classical
  suffices li : LinearIndependent S (f ∘ z) from
    ⟨Basis.mk li (h.span.base bc u).ge, fun i => by simp⟩
  let b := Basis.span h.li
  let l := ((r • LinearMap.id).codRestrict _ h.span)
  have eq (i) : l (z i) = r • b i := Subtype.ext (by simp [l,b])
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  let a : V →ₛₗ[τ] S := τ.toSemilinearMap.comp ((b.coord i).comp l)
  have c := congrArg (bc.lift a) hg
  simp only [Function.comp_apply, map_sum, map_smul, bc.lift_apply, map_zero] at c
  change ∑ j, g j * τ (b.repr (l (z j)) i) = 0 at c
  simpa [eq, apply_ite τ, Finsupp.single_apply, u.mul_left_eq_zero] using c

variable [Algebra ℚ R] [Algebra.FiniteType ℚ R]

lemma realize (p : Ideal R) [p.IsPrime] : ∃ σ : R →+* ℂ, RingHom.ker σ = p := by
  have : LocallyOfFiniteType (Sp.map (algebraMap ℚ R)) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨a,h⟩ := (Sp.map (algebraMap ℚ R)).complex_point ⟨p,inferInstance⟩
  exact ⟨a.toRingHom, by rw [← Sp.support_asIdeal_field,h]⟩

variable (R V) in
def Constant : Prop :=
  ∀ ⦃A B : Type⦄ [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {σ τ : R →+* ℂ} {f : V → A} {g : V → B},
    IsBC σ f → IsBC τ g → finrank ℂ A = finrank ℂ B

variable [IsDomain R] [Module.Finite R V]

lemma Constant.after (h : Constant R V)
    {A : Type} [AddCommGroup A] [Module ℂ A]
    {σ : R →+* ℂ} {f : V → A} (bc : IsBC σ f)
    (span : Submodule.span ℂ (Set.range (f ∘ z)) = ⊤)
    (rank : Fintype.card ι = finrank ℂ A) :
    ∃ r, σ r ≠ 0 ∧ After z r := by
  obtain ⟨r,hr,s⟩ := spans_after bc span
  refine ⟨r,hr,s,?_⟩
  obtain ⟨τ,e⟩ := realize (⊥ : Ideal R)
  have inj := (RingHom.injective_iff_ker_eq_bot τ).mpr e
  let := τ.toAlgebra
  let g := TensorProduct.mk R ℂ V 1
  have b : IsBC τ g := (TensorProduct.isBaseChange R V ℂ).isBC
  have u : IsUnit (τ r) := isUnit_iff_ne_zero.mpr (by
    rw [Ne, map_eq_zero_iff _ inj]; rintro rfl; exact hr (map_zero _))
  have li : LinearIndependent ℂ (g ∘ z) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,s.base b u,finrank_top,
      ← h bc b,rank]
  refine Fintype.linearIndependent_iff.mpr fun a eq i => inj ?_
  rw [map_zero]
  refine Fintype.linearIndependent_iff.mp li (τ ∘ a) ?_ i
  simp only [Function.comp_apply, ← b.map_smul, ← map_sum, eq, map_zero]

lemma lifts {A U : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {f : U → A} (h : Submodule.span ℂ (Set.range f) = ⊤)
    {k : ℕ} (e : finrank ℂ A = k) :
    ∃ z : Fin k → U, Submodule.span ℂ (Set.range (f ∘ z)) = ⊤ := by
  obtain ⟨s,hs,g,li⟩ := exists_linearIndependent ℂ (Set.range f)
  rw [h, ← Subtype.range_coe (s := s)] at g
  let b := Basis.mk li g.ge
  have := li.finite
  let := Fintype.ofFinite s
  let i := (Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans e)).symm
  choose z hz using fun j => hs (i j).property
  exact ⟨z, by rw [show f ∘ z = Subtype.val ∘ i from funext hz, i.surjective.range_comp, g]⟩

lemma Constant.flat (h : Constant R V) : Module.Flat R V := by
  refine Module.flat_of_localized_maximal V fun p _ => ?_
  obtain ⟨σ,e⟩ := realize p
  let := σ.toAlgebra
  have bc := (TensorProduct.isBaseChange R V ℂ).isBC
  obtain ⟨z,s⟩ := lifts bc.span_range rfl
  obtain ⟨r,hr,a⟩ := h.after bc s (Fintype.card_fin _)
  have rp : r ∈ p.primeCompl := (show r ∉ p by rw [← e]; exact hr)
  obtain ⟨b,-⟩ := a.base (LocalizedModule.isBaseChange p.primeCompl V).isBC
    (IsLocalization.map_units _ (⟨r,rp⟩ : p.primeCompl))
  have := Module.Free.of_basis b
  exact Module.Flat.trans R (Localization p.primeCompl) _

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement
