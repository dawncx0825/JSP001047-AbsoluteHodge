module
public import Bridge.OrbitMinorAction
public import Bridge.IsolateCertDual

/-! Low integral rows from a vector certificate factor integrally through
the actual orbit matrix, even after changing the home marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitMinor
open Matrix Module Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
local notation "Z" => ℤ_[2]
local notation "F" => ℚ_[2]
variable {n m : Type} {I G : Type*} [Fintype n] {q : ℕ}

theorem Pivot.factor {x : I → n → Z} (p : Pivot x q) (B : Matrix m n ℤ)
    (hb : ∀ i, (fun j => (B i j : F)) ∈
      Submodule.span Z (Set.range fun i j => (x i j : F))) :
    ∃ U : Matrix m (Fin q) Z, B.map (Int.cast : ℤ → Z) = U * p.T := by
  let f := (Algebra.linearMap Z F).compLeft n
  let L := f.comp p.T.vecMulLinear
  have hL : Submodule.span Z (Set.range fun i j => (x i j : F)) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨p.coeff i,congrArg f (p.expand i)⟩
  choose u hu using fun i => show ∃ u, L u = fun j => (B i j : F) from hL (hb i)
  refine ⟨of u,?_⟩
  ext i j
  apply PadicInt.ext
  exact (PadicInt.coe_intCast (B i j)).trans (congrFun (hu i) j).symm

variable [DecidableEq n] [Group G]

def fieldRep (ρ : G →* GL n Z) : G →* GL n F :=
  (GeneralLinearGroup.map (algebraMap Z F)).comp ρ

theorem field_orbit (ρ : G →* GL n Z) (e : n → ℤ) :
    integralVectorOrbit (dualGroup (fieldRep ρ).range) e =
      Set.range (fun g j => (orbit ρ e g j : F)) := by
  have he (g : G) : (fieldRep ρ g).valᵀ *ᵥ (fun i => (e i : F)) =
      (fun j => (orbit ρ e g j : F)) := by
    rw [mulVec_transpose]
    have he' : (fun i => (e i : F)) = (algebraMap Z F) ∘ (fun i => (e i : Z)) :=
      funext fun i => (PadicInt.coe_intCast (e i)).symm
    rw [he']
    exact funext fun j =>
      ((algebraMap Z F).map_vecMul (ρ g).val (fun i => (e i : Z)) j).symm
  ext w
  constructor
  · rintro ⟨_,⟨_,⟨g,rfl⟩,rfl⟩,rfl⟩
    refine ⟨g⁻¹,?_⟩
    refine (he g⁻¹).symm.trans ?_
    rw [map_inv]
    rfl
  · rintro ⟨g,rfl⟩
    refine ⟨_,⟨_,⟨g⁻¹,rfl⟩,rfl⟩,?_⟩
    change ((fieldRep ρ (g⁻¹))⁻¹).valᵀ *ᵥ (fun i => (e i : F)) = _
    rw [map_inv,inv_inv,he]

theorem Pivot.factor_home {ρ : G →* GL n Z} {e : n → ℤ} (p : Pivot (orbit ρ e) q)
    (B : Matrix m n ℤ) (hb : ∀ i, (fun j => (B i j : F)) ∈
      Submodule.span Z (integralVectorOrbit (dualGroup (fieldRep ρ).range) e))
    (t : G) :
    ∃ U : Matrix m (Fin q) Z,
      B.map (Int.cast : ℤ → Z) = U * (p.T * (ρ t)⁻¹.val) := by
  rw [field_orbit] at hb
  obtain ⟨U,h⟩ := p.factor B hb
  refine ⟨U * (p.induced t).val,?_⟩
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (p.induced t).val,p.intertwine,
    Matrix.mul_assoc p.T,Units.mul_inv,Matrix.mul_one,h]

/-- At a packet with actual transport t, the transported coefficient row
recovers the original marked row before any reduction modulo powers of two. -/
theorem Pivot.recover {ρ : G →* GL n Z} {e : n → ℤ} (p : Pivot (orbit ρ e) q)
    (t : G) : (p.coeff 1 ᵥ* (p.induced t).val) ᵥ* (p.T * (ρ t)⁻¹.val) =
      (fun j => (e j : Z)) := by
  rw [vecMul_vecMul,← Matrix.mul_assoc,p.intertwine,Matrix.mul_assoc,
    Units.mul_inv,Matrix.mul_one,p.mark]

/-- A marking modulo a power of two can use the smaller induced representation. -/
theorem Pivot.hit_mod {ρ : G →* GL n Z} {e : n → ℤ} (p : Pivot (orbit ρ e) q)
    {R : Type} [CommRing R] (f : Z →+* R) (i : Fin q) (t : G)
    (h : GeneralLinearGroup.map f (p.induced t) =
      GeneralLinearGroup.map f (p.induced (p.pick i))) :
    f ∘ p.coeff t = Pi.single i 1 := by
  have h' : (p.induced t).val.map f = (p.induced (p.pick i)).val.map f :=
    congrArg Units.val h
  funext j
  rw [← p.coordinate,Function.comp_apply,RingHom.map_vecMul,h',
    ← RingHom.map_vecMul,p.hit]
  by_cases hij : j = i
  · subst j; simp
  · simp [hij]

end AbsoluteHodge.Bridge.OrbitMinor
