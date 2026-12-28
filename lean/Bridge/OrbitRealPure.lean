module
public import Bridge.OrbitRealHodge
public import Bridge.OrbitRealUnit

/-! The full polarization of the panel with an added unit follows
from the original, recentered degree slice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec PeriodBounds.MarkedSystems

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {B : Pairing I}

def atUnit : (I × Unit → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun x i := x (i,())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensor_tate_iff (X : MHS I) (p j : ℤ) (v : I × Unit → ℂ) :
    v ∈ (X.tens (MHS.step Unit (-p))).F j ↔ atUnit v ∈ X.F (p+j) := by
  rw [MHS.tens_F]
  constructor
  · suffices h : convSub vecTensor X.F (MHS.step Unit (-p)).F j ≤
        (X.F (p+j)).comap atUnit from fun hv => h hv
    apply convSub_le
    intro a b hab
    apply Submodule.map₂_le.mpr
    intro x hx y hy
    rw [Submodule.mem_comap]
    have e : atUnit (vecTensor x y) = y () • x := by
      ext1 i
      exact mul_comm _ _
    rw [e]
    by_cases hb : b ≤ -p
    · exact (X.F _).smul_mem _ (X.opposed.antiF (by omega) hx)
    · rw [MHS.step_F,stepF,ite_eq_right hb,Submodule.mem_bot] at hy
      rw [hy,Pi.zero_apply,zero_smul]
      exact zero_mem _
  · intro hv
    have ht : (1 : Unit → ℂ) ∈ (MHS.step Unit (-p)).F (-p) := by simp [MHS.step_F,stepF]
    have hs := apply_mem_convSub (A := X.F) (B := (MHS.step Unit (-p)).F) vecTensor hv ht
    have e : vecTensor (atUnit v) (1 : Unit → ℂ) = v := by
      ext1 ⟨i,⟨⟩⟩
      simp [atUnit]
    rwa [e,show p + j + -p = j by omega] at hs

theorem dual_tate_iff (X : MHS I) (p j : ℤ) (v : I × Unit → ℂ) :
    v ∈ (X.tens (MHS.step Unit (-p))).dual.F j ↔
      atUnit v ∈ dotPerp (X.F (p+(1-j))) := by
  rw [MHS.dual_F,mem_dotPerp,mem_dotPerp]
  have e (x : I × Unit → ℂ) : v ⬝ᵥ x = atUnit v ⬝ᵥ atUnit x := by
    simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_unique]
    rfl
  constructor
  · intro h x hx
    let y := fun z : I × Unit => x z.1
    exact (e y).symm.trans (h y ((tensor_tate_iff X p (1-j) y).mpr hx))
  · intro h x hx
    exact (e x).trans (h _ ((tensor_tate_iff X p (1-j) x).mp hx))

def mirror (F : Filtration I) : Filtration I := fun j => dotPerp (F (1-j))

theorem mirror_pure {F : Filtration I} {G : Filtration (Option I)}
    (h : B.Pure F) (hg : WithUnit (mirror F) G) :
    (unitPairing (inversePairing B)).Pure G := unit_pure hg (dual_pure h)

theorem rowPanel_steps (X : Panel 2 W I) (p : ℤ) (s : W.Mark) :
    WithUnit (mirror (fun j => (X.fiber s).F (p+j))) ((rowPanel X p).fiber s).F := by
  intro j x
  rw [rowPanel,renumber_F]
  change x ∘ rowNumbers I ∈ ((MHS.step Unit (-0)).sum
    ((X.fiber s).tens (MHS.step Unit (-p))).dual).F j ↔ _
  rw [MHS.sum_F,mem_sumSub,MHS.step_F,dual_tate_iff]
  apply and_congr _ Iff.rfl
  by_cases hj : 0 < j
  · rw [neg_zero,stepF,ite_eq_right (not_le.mpr hj),Submodule.mem_bot]
    exact ⟨fun h _ => congrFun h (),fun h => funext fun ⟨⟩ => h hj⟩
  · simp [stepF,le_of_not_gt hj,hj]

theorem rowPanel_pure {X : Panel 2 W I} {p : ℤ} {s : W.Mark}
    (h : B.Pure (fun j => (X.fiber s).F (p+j))) :
    (unitPairing (inversePairing B)).Pure ((rowPanel X p).fiber s).F :=
  mirror_pure h (rowPanel_steps X p s)

end AbsoluteHodge.Bridge.Disk
