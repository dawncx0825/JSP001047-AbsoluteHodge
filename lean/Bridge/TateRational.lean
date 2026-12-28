module
public import Bridge.TateCoordinates
import OAI.NumberTheory.Transcendence.Geo.Betti.Units
public import Bridge.TateGalPair
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {S : SchFT W.A} (hs : Smooth S.π) (hp : IsProjective S.π)
    {i j : ℤ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (m : Marking W I (Cell.single S) i) (n : Marking W J (Cell.single S) j)
    {A : HodgeSystem 2 W I} {M : HodgeSystem 2 W J}
local notation "Z" => asQP S hs hp
local notation "P" => ℚ_[2]


def gram : Matrix I J ℚ :=
  Matrix.of fun a b =>
    (Z).pd (asQP_proj S hs hp) (W.loc W.zero).toRingHom ℚ
      (bettiBasis hs hp m a).val (bettiBasis hs hp n b).val

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem gram_surj {d : ℕ} (hd : (Z).Dim d) (e : i+j=2*d) :
    Function.Surjective (gram hs hp m n).mulVec := by
  let b := bettiBasis hs hp m
  let c := bettiBasis hs hp n
  let L := slicePair ((Z).pd (asQP_proj S hs hp) (W.loc W.zero).toRingHom ℚ) i j
  have pf : L.IsPerfPair :=
    (Z).pd_slice_perfect (asQP_proj S hs hp) hd (W.loc W.zero).toRingHom ℚ e
  intro y
  obtain ⟨z,hz⟩ := pf.bijective_right.2 (b.constr ℚ y)
  refine ⟨c.equivFun z,?_⟩
  funext a
  have v : L (b a) z = y a :=
    (congrArg (fun f => f (b a)) hz).trans (b.constr_basis ℚ y a)
  rw [← v]
  have r := congrArg (L (b a)) (c.equivFun.symm_apply_apply z)
  rw [Basis.equivFun_symm_apply,map_sum] at r
  refine Eq.trans ?_ r
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem gram_action {d : ℕ} (hd : (Z).Dim d) (h : m.DefinesRail A) (u : n.DefinesRail M)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a) :
    let r := W.via σ.toRingHom k
    let b := (gram hs hp m n).map (algebraMap ℚ P)
    (A.tr W.zero W.zero r).valᵀ * b * (M.tr W.zero W.zero r).val =
      (coeff ((W.chi 2 r)⁻¹) ^ d) • b := by
  apply pd_matrix (Z) (asQP_proj S hs hp) hd A M σ k
    (fun a => (castVector hs hp m a).val) (fun l => (castVector hs hp n l).val) _
    _ (read_total hs hp m h σ k) (read_total hs hp n u σ k)
  intro a l
  exact (Z).pd_coeff (asQP_proj S hs hp) (W.loc W.zero).toRingHom
    (algebraMap ℚ P) (bettiBasis hs hp m a).val (bettiBasis hs hp n l).val

omit [Fintype I] [DecidableEq I] in
theorem degree_bound {d p : ℕ} (hd : (Z).Dim d) [Nonempty I]
    (m : Marking W I (Cell.single S) (2*(p:ℤ))) : p ≤ d := by
  by_contra! h
  let r := (W.loc W.zero).toRingHom
  let j := 2*(d:ℤ)-2*p
  have hj : j < 0 := by unfold j; omega
  have h₀ : Subsingleton ((Betti.cochain ℚ (S.pt (Sp.pt r))).H j) :=
    Betti.cohom_subsingleton_neg hj
  have h₁ := (Cell.singleB (Sp.pt r) ℚ j S).injective.subsingleton
  have h₂ := (cellBetti S hs hp r ℚ j).injective.subsingleton
  have pf := (Z).pd_slice_perfect (asQP_proj S hs hp) hd r ℚ
    (i := 2*(p:ℤ)) (j := j) (by unfold j; omega)
  obtain ⟨l⟩ := ‹Nonempty I›
  apply (bettiBasis hs hp m).ne_zero l
  apply pf.bijective_left.1
  rw [map_zero]
  ext y
  rw [h₂.elim y 0,map_zero]
  rfl

#print axioms gram_surj
#print axioms gram_action
#print axioms degree_bound
end AbsoluteHodge.Bridge.RankTest.Tate
