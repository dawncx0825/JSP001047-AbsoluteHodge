module

public import Polar.ProjectiveSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cellar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist

public noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open P6.PathMark.Character
open scoped Topology Common.Analytic


section Transport
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {A : Rzn V} {D : Rzn W} {f : V →ₗ[ℚ] W} {l : Filter (GalAbs ℚ)}

private theorem fixed_sub (h : A.Hom D f l) (hf : Function.Injective f)
    (hd : ∀ᶠ g in l, D.ρ g = 1) :
    ∀ᶠ g in l, A.ρ g = 1 := by
  filter_upwards [h.gal, hd] with g hg he
  apply LinearMap.ext
  intro x
  apply (BC.injective_bc ℚ_[2]).mpr hf
  rw [hg, he, Module.End.one_apply, Module.End.one_apply]

private theorem fixed_quot (h : A.Hom D f l) (hf : Function.Surjective f)
    (ha : ∀ᶠ g in l, A.ρ g = 1) :
    ∀ᶠ g in l, D.ρ g = 1 := by
  filter_upwards [h.gal, ha] with g hg he
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (BC.surjective_bc ℚ_[2]).mpr hf y
  rw [← hg, he, Module.End.one_apply, Module.End.one_apply]

end Transport

local notation "q" => algebraMap ℚ Qbar

/-- In top degree the trace is injective: the point class has trace one
and the homogeneous rational space has dimension at most one. -/
theorem space_trace_inj (n : ℕ) :
    Function.Injective ((Space (n+1)).trace (QP.ps_proj ℚ (Fin (n+1))) archQ ℚ ∘ₗ
      (Space (n+1)).BQ.sliceIn ℚ (2*(n:ℤ))) := by
  let S := Space (n+1)
  let y : S.pt archQ := (Space.lastChart n).incl.hom.app archQ (fun _ => 0)
  let a := S.pointClass archQ y (1 : ℚ)
  have hd : S.BQ.Deg (2*(n:ℤ)) a := S.pointClass_deg (Space.dim n) archQ y 1
  have ht : S.trace (QP.ps_proj ℚ (Fin (n+1))) archQ ℚ a = 1 :=
    S.trace_pointClass _ (Space.dim n) archQ y 1
  have hn : a ≠ 0 := fun he => zero_ne_one ((map_zero _).symm.trans (he ▸ ht))
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, hc⟩ := Space.thin hd hn x.property
  change S.trace (QP.ps_proj ℚ (Fin (n+1))) archQ ℚ x.val = 0 at hx
  rw [hc, map_smul, ht, smul_eq_mul, mul_one] at hx
  apply Subtype.ext
  rw [hc, hx, zero_smul]
  rfl

private theorem space_top_tate (n : ℕ) :
    ∀ᶠ g in (⊤ : Filter (GalAbs ℚ)),
      (((Space (n+1)).realizeN q (2*(n:ℤ))).twist n).ρ g = 1 := by
  apply fixed_sub (((Space (n+1)).hom_trace_seat_slice (QP.ps_proj _ _)
    (Space.dim n) q (2*(n:ℤ))).of_rat.twist n) (space_trace_inj n)
  simp [twist_tate, unit_ρ]

/-- Every even degree of projective space over ℚ is fixed after its Tate
twist, including the empty and out-of-range cases. -/
theorem space_tate (p n : ℕ) :
    ∀ᶠ g in (⊤ : Filter (GalAbs ℚ)),
      (((Space n).realizeN q (2*(p:ℤ))).twist p).ρ g = 1 := by
  by_cases h : n ≤ p
  · have hinj : Function.Injective (0 : (Space n).BQ.slice (2*(p:ℤ)) →ₗ[ℚ] ℚ) := by
      have zero (x : (Space n).BQ.slice (2*(p:ℤ))) : x.val = 0 := by
        by_contra hn
        obtain ⟨j,hj,e⟩ := Space.sparse (n := n) (i := 2*(p:ℤ)) x.property hn
        omega
      exact fun x y _ => Subtype.ext ((zero x).trans (zero y).symm)
    have hi := (BC.injective_bc ℚ_[2]).mpr hinj
    apply Eventually.of_forall
    intro g
    apply LinearMap.ext
    intro x
    apply hi
    simp
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = p
    · subst n
      exact space_top_tate p
    apply fixed_sub (((Space.last n).hom_seat_slice q (2*(p:ℤ))).of_rat.twist p)
    · exact (Space.last_bij (n := n) (i := 2*(p:ℤ)) (by omega)).injective
    exact ih (by omega)

/-- Changing the coordinate indices preserves triviality of the full
twisted action over ℚ. -/
theorem space_tate_reindex (p : ℕ) (ι : Type) [Fintype ι] :
    ∀ᶠ g in (⊤ : Filter (GalAbs ℚ)),
      (((QP.ps ℚ ι).realizeN q (2*(p:ℤ))).twist p).ρ g = 1 := by
  let e := Fintype.equivFin ι
  let i := psPerm ℚ e
  let j := psPerm ℚ e.symm
  apply fixed_sub ((j.hom_seat_slice q (2*(p:ℤ))).of_rat.twist p) _ (space_tate p _)
  intro x y he
  exact Subtype.ext ((i.B_leftInverse archQ ℚ j (psPerm_symm e)).injective
    (congrArg Subtype.val he))

/-- The dyadic action on every Tate-twisted even cohomology group of
projective space is trivial near the identity. The base ring may be
arbitrary, since the two base changes to Qbar agree. -/
theorem ps_tate {R ι : Type} [CommRing R] [Fintype ι] (b : R →+* Qbar) (p : ℕ) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
      (((QP.ps R ι).realizeN b (2*(p:ℤ))).twist p).ρ g = 1 := by
  apply fixed_sub (((QP.ps R ι).hom_bc_seatN b (.id _) (2*(p:ℤ))).of_seat.twist p)
    Function.injective_id
  apply fixed_quot (((QP.ps ℚ ι).hom_bc_seatN q (.id _) (2*(p:ℤ))).of_seat.twist p)
    Function.surjective_id
  exact (space_tate_reindex p ι).filter_mono le_top

theorem ps_tate_h2 {R ι : Type} [CommRing R] [Fintype ι] (b : R →+* Qbar) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), (((QP.ps R ι).realizeN b 2).twist 1).ρ g = 1 := by
  simpa using ps_tate (ι := ι) b 1

theorem ps_tate_complex {R ι : Type} [CommRing R] [Fintype ι] (b : R →+* Qbar) (p : ℕ) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
      (((QP.ps R ι).realizeN b (2*(p:ℤ))).twist p).rhoC g = 1 := by
  filter_upwards [ps_tate (ι := ι) b p] with g hg
  simp [rhoC, hg]

end AbsoluteHodge.Polar
