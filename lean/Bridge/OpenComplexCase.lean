module
public import Bridge.OpenComplexCaseModel
public import Bridge.OpenComplexCaseTransfer
import ComparisonBridge.Full

/-! The automorphism formulation on an arbitrary smooth projective
complex scheme, with the actual conjugate scheme and both comparison maps.
The source de Rham representative is independent of the automorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ComplexCase
open AlgebraicGeometry CategoryTheory Cardinal OAI.NumberTheory.Transcendence
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable (Y : SchFT ℂ) (p : ℕ)
local notation "n" => (2*(p:ℤ))
local notation "C" => Cell.single Y
local notation "ι" => AlgHom.id ℚ ℂ

theorem paired (h : JSP001047) (sm : Smooth Y.π) (pr : IsProjective Y.π)
    (t : ℂ →ₐ[ℚ] ℂ) (v : Betti (C) n t) (hv : Hodge Y p t v) :
    Paired (C) n p (Hodge Y p) t v := by
  let : Geo.Mixed := Geo.Mixed.assembled
  let : ArtinKit := ArtinKit.assembled
  obtain ⟨k,ck,ht,X,sx,px,f,hf⟩ := model Y sm pr
  obtain ⟨w,hw,rfl⟩ := hodge_lift (u := k.val) f p hf t v hv
  exact paired_pull (u := k.val) f p t w hv (h k ht X sx px p _ _ hw)

abbrev conjugate (σ : ℂ ≃ₐ[ℚ] ℂ) := Y.baseChange (Sp.map σ.toAlgHom.toRingHom)
abbrev change (σ : ℂ ≃ₐ[ℚ] ℂ) :=
  Cell.Along.singleCart (Y.cart (Sp.map σ.toAlgHom.toRingHom))

def Absolute (v : Betti (C) n ι) : Prop :=
  ∃ d : (C).HD n, (C).period (ι).toRingHom n d = twisted (C) n p ι v ∧
    (∃ D : ℤ, D ≠ 0 ∧ ∀ l : Nat.Primes, ∃ z : (C).ETZ l n,
      D • etale (C) n ι v l = ((C).etTower l n).toRat z) ∧
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃! w : Betti (Cell.single (conjugate Y σ)) n ι,
      Hodge (conjugate Y σ) p ι w ∧
      (Cell.single (conjugate Y σ)).period (ι).toRingHom n ((change Y σ).pullD n d) =
        twisted (Cell.single (conjugate Y σ)) n p ι w ∧
      ∀ l : Nat.Primes, etale (Cell.single (conjugate Y σ)) n ι w l =
        twistFactor l p σ.toRingEquiv • (change Y σ).pullET l n (etale (C) n ι v l)

theorem absolute_of_paired (v : Betti (C) n ι)
    (h : Paired (C) n p (Hodge Y p) ι v) : Absolute Y p v := by
  let : Geo.Mixed := Geo.Mixed.assembled
  let : ArtinKit := ArtinKit.assembled
  obtain ⟨d,hd,lift,trans⟩ := h
  refine ⟨d,hd,lift,?_⟩
  intro σ
  let f := change Y σ
  let u := σ.toAlgHom
  obtain ⟨w,⟨hw,dw,ew⟩,_⟩ := trans ((ι).comp u)
  let z := restrictB (u := u) f p ι w
  have hz : Hodge (conjugate Y σ) p ι z := by
    unfold Hodge z restrictB
    rw [← Cell.coeffB_algebraMap,Cell.Along.coeffB_pullB,Cell.coeffB_algebraMap]
    exact f.pullB_mem_F (show (ι).toRingHom.comp u.toRingHom = ((ι).comp u).toRingHom from rfl) hw
  have he (l : Nat.Primes) : etale (Cell.single (conjugate Y σ)) n ι z l =
      twistFactor l p σ.toRingEquiv • f.pullET l n (etale (C) n ι v l) := by
    unfold z
    rw [etale_restrict,ew σ rfl,map_smul]
  refine ⟨z,⟨hz,period_restrict (u := u) f p ι w d dw,he⟩,?_⟩
  intro y hy
  let l : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact BET_injective (Cell.single (conjugate Y σ)) _ n l ((hy.2.2 l).trans (he l).symm)

theorem absolute (h : JSP001047) (sm : Smooth Y.π) (pr : IsProjective Y.π)
    (v : Betti (C) n ι) (hv : Hodge Y p ι v) : Absolute Y p v :=
  absolute_of_paired Y p v (paired Y p h sm pr ι v hv)

#print axioms paired
#print axioms absolute
end AbsoluteHodge.Bridge.ComplexCase
