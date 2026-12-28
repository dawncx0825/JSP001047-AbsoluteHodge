module
public import Bridge.ChartPencil
public import Bridge.OrbitRealArcOpen
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open Disk.Arc MvPolynomial

omit [Fintype ι] in
theorem along (s : ι → ℂ) (z : ℂ) (p : MvPolynomial (Option ι) ℂ) :
    Polynomial.eval₂ (eval s) z (optionEquivLeft ℂ ι p) = aeval (component (s,z)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul]
    cases i <;> simp [component]

omit [Fintype ι] in
theorem through_tube {D : Space ι} {good : Set (Space ι)} (cut : Through D good) :
    ∃ d : MvPolynomial ι ℂ, d ≠ 0 ∧ Tube good {s | eval s d ≠ 0} := by
  obtain ⟨p,hp,m⟩ := cut
  refine tube_of_polynomial good (fun s => eval s) (fun r => r.continuous_eval)
    (optionEquivLeft ℂ ι p) ?_ ?_
  · exact (map_ne_zero_iff _ (optionEquivLeft ℂ ι).injective).mpr
      (fun e => hp (e ▸ map_zero _))
  · intro s z h
    rw [along]
    exact by_contra fun he => h (m _ he)

#print axioms through_tube
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
