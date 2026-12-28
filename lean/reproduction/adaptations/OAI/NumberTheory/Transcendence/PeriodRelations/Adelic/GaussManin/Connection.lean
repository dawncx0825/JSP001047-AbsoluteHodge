module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Variation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSConn
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Log.SmoothPull
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Connection

Mostly adaptations of:
* One/H/IVHS/LineData and Conn
* Geo/Katz/CalibrationProof and LogConn
* Geo/Along/Naive

Base form and derivative; scalar rule; calibration
of the vertex operator by roof; naturality.
Vertex-to-cell compatibility, also filtered Griffiths rule
for the vertex operator.

* `Vtx`: log families
* `pointOp`: ordinary smooth families
* `Family.katz`: calibration
* `cellOp`: cell families with smooth vertices
* `cell_single`: transfer from results at cell operator
  to results at pointOp. Includes a transfer trick at
  cochains for proving things about singletons using
  lemmas on cells mapped from diagram categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory AlgebraicGeometry Polynomial LogFam LogSch Module

variable {K : Type} [Field K]

namespace Loc

section Coord
open KaehlerDifferential
variable {R : Type} [CommRing R] [Algebra K R]
variable (K) in
private def Coord (t : R) : Prop :=
  ∃ b : Basis Unit R Ω[R⁄K], b () = D K R t

variable {t : R}

private theorem Coord.deriv (h : Coord K t) (v : Derivation K R R) (hv : v t = 1)
    (x : R) :
    D K R x = v x • D K R t := by
  obtain ⟨b, hb⟩ := h
  have e : v.liftKaehlerDifferential = b.coord () := by
    apply b.ext
    intro i
    have hv' : v.liftKaehlerDifferential (b ()) = 1 := by simp [hb, hv]
    simpa using hv'
  rw [← hb, ← v.liftKaehlerDifferential_comp_D, e]
  simpa using (b.sum_repr (D K R x)).symm

private lemma Coord.unique (h : Coord K t) :
    ∃! D : Derivation K R R, D t = 1 := by
  obtain ⟨b, hb⟩ := h
  have e : (b.coord ()) (D K R t) = 1 := by simp [← hb]
  refine ⟨(b.coord ()).compDer (D K R), e, fun v hv => Derivation.ext fun x => ?_⟩
  change _ = (b.coord ()) (D K R x)
  rw [Coord.deriv ⟨b, hb⟩ v hv x, map_smul, e, smul_eq_mul, mul_one]

private lemma Coord.dx (h : Coord K t)
    {S : Type} [CommRing S] {P : Prelog S} (diff : Diff P)
    (φ : R →+* S) (hc : ∀ c, diff.dx (φ (algebraMap K R c)) = 0)
    (v : Derivation K R R) (hv : v t = 1)
    (a : R) :
    diff.dx (φ a) = φ (v a) • diff.dx (φ t) := by
  let _ := Module.compHom diff.Omega φ
  let _ := Module.compHom diff.Omega (algebraMap K R)
  have : IsScalarTower K R diff.Omega := .of_algebraMap_smul fun _ _ => rfl
  let g : R →ₗ[K] diff.Omega :=
    ⟨diff.dx.comp φ.toAddMonoidHom, fun c x => by
      change diff.dx (φ (c • x)) = _
      rw [Algebra.smul_def, map_mul, Diff.dx_mul, hc, smul_zero, add_zero]
      rfl⟩
  let f := Derivation.mk' g (fun x y => by
      change diff.dx (φ (x * y)) = _
      rw [map_mul, Diff.dx_mul]
      rfl)
  change f a = v a • f t
  rw [← f.liftKaehlerDifferential_comp_D, h.deriv v hv a, map_smul,
    f.liftKaehlerDifferential_comp_D]

private lemma hasCoord (p : K[X]) : Coord K (coord p) := by
  have : Algebra.FormallyEtale K[X] (Loc p) :=
    .of_isLocalization (Submonoid.powers p)
  let b := (Basis.singleton Unit K[X]).map (polynomialEquiv K).symm
  have hb : b () = D K K[X] X := by simp [b, polynomialEquiv_symm]
  have e := (isBaseChange_of_formallyEtale K K[X] (Loc p)).isBC
  exact ⟨e.basis b, by rw [e.basis_apply, hb, map_D]⟩

end Coord

variable (p : K[X])

lemma derivative :
    ∃! v : Derivation K (Loc p) (Loc p), v (coord p) = 1 := (hasCoord p).unique

abbrev proj := unitsMap (Sp.map (c p))

def dt : (proj p).OneForm :=
  (proj p).family.diff.dx (spScalars _ (coord p))

lemma deriv_const (a : K) :
    HasDeriv (proj p) (dt p) (spScalars _ (c p a)) 0 := by
  rw [← unitsMap_mapSec]
  exact .constBase _

lemma deriv (v : Derivation K (Loc p) (Loc p)) (hv : v (coord p) = 1) (a : Loc p) :
    HasDeriv (proj p) (dt p) (spScalars _ a) (spScalars _ (v a)) := by
  intro x
  exact (hasCoord p).dx _ (((Sp (Loc p)).𝒪.eval _ x ()).comp (spScalars _))
    (fun b => (deriv_const p b x).trans (zero_smul _ _)) v hv a

lemma smooth : Smooth (Sp.map (c p)) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  have : Algebra.Smooth K[X] (Loc p) :=
    .of_isLocalization_Away p
  have : Algebra.Smooth K K[X] := {}
  exact RingHom.smooth_algebraMap.mpr (.comp K K[X] (Loc p))

lemma chart (x : Sp (Loc p)) :
    (Sp.map (c p)).Chart x (fun _ : Unit => spScalars _ (coord p) x ()) := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  apply Sp.chart_map (z := fun _ : Unit => coord p)
  · have := smooth p
    exact (Sp.fp_map_iff _).mp (by infer_instance)
  · rw [c, IsScalarTower.algebraMap_eq K K[X] (Loc p)]
    have he : (pol p).FormallyEtale :=
      RingHom.formallyEtale_algebraMap.mpr
        (.of_isLocalization (Submonoid.powers p))
    exact he.formalChart_polynomial Polynomial.X (by simp)

lemma dt_basis (x : Sp (Loc p)) :
    ∃ b : Basis Unit ((Sp (Loc p)).Os x) ((proj p).family.diff.stalk x).Omega,
      b () = dt p x () := by
  have s : (proj p).IsStrict := unitsMap_strict _
  exact ⟨(proj p).family.strictBasis (s x) (chart p x),
    (proj p).family.strictBasis_apply (s x) (chart p x) ()⟩

lemma bij (x : Sp (Loc p)) :
    Function.Bijective (fun r : (Sp (Loc p)).Os x => r • dt p x ()) := by
  obtain ⟨b, hb⟩ := dt_basis p x
  rw [← hb]
  constructor
  · intro a c h
    simpa using congrArg (b.coord ()) h
  · intro z
    have h := b.sum_repr z
    rw [Fintype.sum_unique] at h
    exact ⟨_,h⟩

lemma dual (x : Sp (Loc p)) :
    ∃ v : ((proj p).family.diff.stalk x).Omega →ₗ[(Sp (Loc p)).Os x] (Sp (Loc p)).Os x,
      v (dt p x ()) = 1 := by
  obtain ⟨b, hb⟩ := dt_basis p x
  exact ⟨b.coord (), by rw [← hb]; simp⟩

variable {p}

lemma square {q : K[X]} {r : Loc p →+* Loc q} (h : LocSub r) :
    unitsMap (Sp.map r) ≫ proj p = proj q ≫ 𝟙 _ := by
  rw [Category.comp_id, proj, ← unitsMap_comp, ← Sp.map_comp,
    show r.comp _ = c q from RingHom.ext h.c]

lemma dt_square {q : K[X]} {r : Loc p →+* Loc q} (h : LocSub r) :
    (allows_square (square h)).omegaMap.sections (dt p) = dt q := by
  rw [dt, DiffSh.Allows.sections_dx, dt]
  congr 1
  exact (unitsMap_mapSec ..).trans (congrArg _ h.u)

end Loc

variable {p q : K[X]} {J : Type} [SmallCategory J] {i : ℤ}

section Change

variable {R : Type} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def pullOp (e : M ≃ₗ[R] N) (d : AddMonoid.End N) : AddMonoid.End M :=
  (e.symm.toLinearMap.toAddMonoidHom.comp d).comp e.toLinearMap.toAddMonoidHom

lemma map_pullOp (e : M ≃ₗ[R] N) (d : AddMonoid.End N) (x) :
    e (pullOp e d x) = d (e x) := e.apply_symm_apply _

lemma pullOp_symm (e : M ≃ₗ[R] N) (d : AddMonoid.End N) (x) :
    pullOp e d (e.symm x) = e.symm (d x) := by
  apply e.injective; rw [map_pullOp, e.apply_symm_apply, e.apply_symm_apply]

end Change

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
