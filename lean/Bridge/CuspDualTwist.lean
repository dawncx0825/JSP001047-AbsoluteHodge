module

public import Bridge.CuspPDFiltered
public import Bridge.OrbitRealPure

/-! The actual twist of the domain uses coordinates indexed by I × Unit.
After Poincaré duality in the middle degree, the flags shift by a, and
the weights shift by 2a. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Cell Betti MumfordTate Groups MumfordTate.Spec
set_option maxHeartbeats 1900000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem twisted_dual_weight {M : MHS I} {a r : ℤ} {x : I × Unit → ℂ}
    (hx : x ∈ (M.tens (MHS.step Unit (-a))).dual.W r) :
    atUnit x ∈ M.dual.W (r - 2*a) := by
  rw [MHS.dual_W,mem_dotPerp] at hx ⊢
  intro y hy
  have ht : (1 : Unit → ℂ) ∈ (MHS.step Unit (-a)).W (-a + -a) := by
    rw [MHS.step_W,stepW,ite_eq_left le_rfl]
    trivial
  have hs := apply_mem_convSub (A := M.W) (B := (MHS.step Unit (-a)).W)
    vecTensor hy ht
  rw [show -1 - (r - 2*a) + (-a + -a) = -1 - r by omega] at hs
  have e := hx _ hs
  have d : x ⬝ᵥ vecTensor y (1 : Unit → ℂ) = atUnit x ⬝ᵥ y := by
    simp [dotProduct,Fintype.sum_prod_type,atUnit]
  exact d.symm.trans e

theorem twisted_dual_flag {M : MHS I} {a r : ℤ} {x : I × Unit → ℂ}
    (hx : x ∈ (M.tens (MHS.step Unit (-a))).dual.F r) :
    atUnit x ∈ M.dual.F (r - a) := by
  rw [MHS.dual_F,show 1-(r-a) = a+(1-r) by omega]
  exact (dual_tate_iff M a r x).mp hx

variable {K : Type} [Field K] {s : K →+* ℂ} {D X U : SchFT K}
    {b : D ⟶ X} {j : U ⟶ X} {d : ℕ} {a r : ℤ}
    [AnRegular] [Poincare] [KunB] [ArchTateTheory]
    (u : (single U).Frames s d I) (v : (pair b).Frames s d J)

theorem middle_pd_weight (p : SFT.PDPair b j d) (e : 2*a=(d:ℤ))
    {x : I × Unit → ℂ} (hx : x ∈ (u.mhs.tens (MHS.step Unit (-a))).dual.W r) :
    v.B (pdMatrix u v j d (by omega) *ᵥ atUnit x) ∈ (pair b).W s ℂ d (r + d) := by
  have h := pdWeight u v p (by omega) (twisted_dual_weight hx)
  rwa [show r - 2*a + 2*(d:ℤ) = r + d by omega] at h

theorem middle_pd_flag (p : SFT.PDPair b j d) (e : 2*a=(d:ℤ))
    {x : I × Unit → ℂ} (hx : x ∈ (u.mhs.tens (MHS.step Unit (-a))).dual.F r) :
    v.B (pdMatrix u v j d (by omega) *ᵥ atUnit x) ∈ (pair b).F s d (r + a) := by
  have h := pdFiltered u v p (by omega) (twisted_dual_flag hx)
  rwa [show r - a + (d:ℤ) = r + a by omega] at h

#print axioms middle_pd_weight
#print axioms middle_pd_flag
end AbsoluteHodge.Bridge.Disk.Shore.Compact
