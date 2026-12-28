module
public import Bridge.K1PhaseLift
public import Bridge.K1PathTarget
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopCalibration

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison Puiseux
open HodgeBounds.DiagramBounds Seating AnnularComparison ModeEstimates CompositeHeights
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet OAI.Analysis.Harmonic
open Schanuel.ShiftedLattice Schanuel.MovingFlags PriceSelection Arena SeedCompilation PP LimitStates
attribute [local instance] FullBand.Core.holds Arena.Facts.holds StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
attribute [local instance] OriginalSpaceLaws.holds gate_primed stave
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000

variable [Digit] {V : Chapel} {I : Type} {N : ℕ} {J η : ℝ}

theorem seed_performance {a : ℕ → Hour V I} {i : ℕ} {j : I} (p : (a i).Choice j)
    {A B : Arena} (h : A = B) (G : Glow B) (T : Therm) (m : Motifs V A)
    (plan : Plan (a i).SectorChart N) (z : V.J × Fin N) (s : ℂ) (d θ : ℝ)
    (y : (V.oneBlock z.1).Y)
    (hy : y () = (a i).perch p z.1 s (MarkedSystems.Puiseux.q (sectorW d θ))) :
    thaw G J (plan.light V.RankI z
      (moved (a:=a) (i:=i) h ((a i).notesOn T m p d) s θ)) =
    (windings plan z).performance G T J (h ▸ m) p s (sectorW d θ) y := by
  subst B
  unfold WindingLayout.performance windings
  rw [WindingLayout.single_toast,hy]
  change G.record (A.shift (A.shift _ (-T.l)) J) = _
  rw [Arena.shift_shift,show -T.l + J = J - T.l by ring]
  rfl

variable {a : Hour V I} {plan : Plan a.SectorChart N} {t : Tent V}
    {k : ℝ} {c : GateScale k} {K : Type} [Field K] [NumberField K]
    {q : ArithmeticGates t (windings plan)} {M : ℕ} {X : ℝ}
    {φ : K →+* qbar} (r : q.Receipt φ M X) {j : I} {p p' : a.Choice j}
    {S : Bool → ℝ} {z : V.J × Fin N}

include r in
theorem gong_agree (hp : a.TunedIn p t.g) (hp' : a.TunedIn p' t.g)
    (eq : p.σ.comp φ = p'.σ.comp φ) (hd : Depth t S)
    (hs : Real.exp (-S true) < t.rs) (v : t.Eye) (x w : Circle) :
    let P := fun p : a.Choice j =>
      (q.loopData z).gong c.fuel η p (rim (S true) x)
        (fun _ => (hd.annulusPair v q.e).phase w)
    P p = P p' := by
  funext n i
  apply Units.ext
  have h := annular_eval (z:=z) (c:=c) (n:=n) (η:=η) r hp hd hs v x w i
  rw [eq] at h
  exact h.symm.trans (annular_eval (z:=z) (c:=c) (n:=n) (η:=η) r hp' hd hs v x w i)

#print axioms seed_performance
#print axioms gong_agree
end AbsoluteHodge.Bridge.K1
