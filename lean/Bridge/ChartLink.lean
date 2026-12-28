module
public import Bridge.ChartCritical
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

variable [Connectivity] [Smooth Y.π] [PreirreducibleSpace Y.X]
    (R : Perturbation ι Y) (hr : Y.Renders R.h)
    {good : Set ((ι → ℂ) × ℂ)} {d : MvPolynomial ι ℂ}
    (tube : Tube good {s | MvPolynomial.eval s d ≠ 0})
    (bad : ∀ s (x : Y.ratPt), Y.π.Critical x.val (R.fiber s) → (s,value R s x) ∉ good)
include hr tube bad

theorem bypass (s : (V).ratPt) (sd : MvPolynomial.eval (Params.coord s) d ≠ 0)
    (x y : Y.ratPt) (hx : Y.π.Critical x.val (R.fiber (Params.coord s)))
    (hy : Y.π.Critical y.val (R.fiber (Params.coord s))) :
    ∃ p : Path (Params.coord s,value R (Params.coord s) x) (Params.coord s,value R (Params.coord s) y),
      ∃ r : ℝ, 0 < r ∧ ∀ t (w : ℂ), w ≠ 0 → ‖w‖ < r → ((p t).1, (p t).2 + w) ∈ good := by
  obtain ⟨M⟩ := R.exists_model
  have := M.smooth hr
  have := M.preirreducibleSpace hr
  obtain ⟨a,ha,ea⟩ := M.exists_pt x s hx
  obtain ⟨b,hb,eb⟩ := M.exists_pt y s hy
  let U := M.f.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen d)
  have mem (z : M.C.ratPt) : z.val.support ∈ U ↔ MvPolynomial.eval (Params.coord (M.f.pt z)) d ≠ 0 :=
    by
      change M.f.hom z.val.support ∈ PrimeSpectrum.basicOpen d ↔ _
      rw [← support_pt]
      exact Params.mem_basicOpen (M.f.pt z) d
  obtain ⟨p,hp⟩ := joinedIn_open U a b ((mem a).mpr (ea.symm ▸ sd)) ((mem b).mpr (eb.symm ▸ sd))
  let c := continuousValue R M
  refine ⟨(p.map c).cast (by simp [ea,ha]) (by simp [eb,hb]),tube.along _ ?_ ?_⟩
  · exact fun t => (mem _).mp (hp t)
  · exact fun t => bad _ _ (M.critical (p t))

#print axioms bypass
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
