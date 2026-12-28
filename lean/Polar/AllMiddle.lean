module
public import Polar.Witness
public import Polar.ScalarAction
public import Polar.ProjectiveSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cellar

/-! A fixed vector in the orbit hull has a fixed Weyl partner in the
middle degree. The argument uses no primitivity condition on the input. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic
variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)

theorem ps_line {I : Type} [Fintype I] (a : ((QP.ps R I).B (arch b) ℂ).slice 2) :
    ∀ᶠ σ in 𝓝 1, ∃ c : ℂ, c ≠ 0 ∧ totalAct (QP.ps R I) b 0 σ a.val = c • a.val :=
  line_action _ b (ps_h2_thin archQ
    (fun n _ _ hx hn hy => P6.PathMark.Character.Space.thin (n := n) hx hn hy) b) a

theorem all_middle_local (hp : X.Proj) (hd : X.Dim (2*p))
    (rule : Contractions (weightZero X b p))
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    ∀ᶠ σ in 𝓝 1, (weightZero X b p).rhoC σ (emb ℂ v) = emb ℂ v := by
  have := hp
  obtain ⟨I, hI, i, _, g, a, he⟩ := exists_fs_cup X hp b
  exact (middleDuality X b p hp hd).fixed_of_witness rule
    (disjoint_weightZero X b p hp)
    (weyl_witness X b p hp hd g (smoothAct_L b p i g a he (ps_line b a)))
    v (hodge_weightZero X b p hv)

theorem all_middle_orbit (hp : X.Proj) (hd : X.Dim (2*p))
    (rule : Contractions (weightZero X b p))
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) : geometricOrbitFinite X b p v :=
  to_gact X b p v (finite_of_local (acts_weightZero X b p) v
    (all_middle_local X b p hp hd rule v hv))

end AbsoluteHodge.Polar
