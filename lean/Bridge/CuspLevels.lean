module
public import Bridge.CuspClass
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies IteratedPeriods Etale Cell Deep
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {H G : Hall}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {i j : ℤ} {C : Cell (SchFT H.A)} {D : Cell (SchFT G.A)}
    {m : Marking H I C i} {n : Marking G J D j}
    {X : ArithmeticSystem p H I} {Y : ArithmeticSystem p G J}
    {s : H.Mark} {t : G.Mark}
    {l : C.Leg (H.port (H.loc s))} {r : D.Leg (G.port (G.loc t))}



/- The two cohomology groups may have torsion. Work with any integral
lifts and cancel a common nonzero integer only after rationalizing. -/
omit [Fintype I] [DecidableEq I] in
theorem lift_marking (M : m.Lattice) (l : C.Leg (H.port (H.loc s))) (p : ℕ) [Fact p.Prime] :
    ∃ x : I → (l.cell.etTower p i).Lim,
      ∀ u, (l.cell.etTower p i).toRat (x u) = m.et p s l u := by
  let := BettiMarkingLaws.holds
  obtain ⟨e,he,lat⟩ := BettiMarkingLaws.basis p m s l
  rw [← he]
  exact Classical.axiomOfChoice (fun u => (lat M).lift u)

theorem reads_of_integer (F : (l.cell.etTower p i).Hom (r.cell.etTower p j))
    (b : Matrix J I ℤ) (x : I → (l.cell.etTower p i).Lim) (y : J → (r.cell.etTower p j).Lim)
    (hx : ∀ u, (l.cell.etTower p i).toRat (x u) = m.et p s l u)
    (hy : ∀ v, (r.cell.etTower p j).toRat (y v) = n.et p t r v)
    (levels : ∀ u, ∃ d : ℕ, d ≠ 0 ∧ ∀ k,
      d • (F.lim (x u)) k = d • ((∑ v, b v u • y v) : (r.cell.etTower p j).Lim) k) :
    ReadsColumns m n l r F (b.map (Int.castRingHom ℚ)) := by
  intro u
  refine ⟨x u,F.lim (x u),hx u,?_,fun _ => rfl⟩
  obtain ⟨d,hd,level⟩ := levels u
  have e : d • F.lim (x u) = d • ∑ v, b v u • y v := by
    apply ATower.Lim.ext
    intro k
    simpa only [ATower.Lim.nsmul_apply] using level k
  have eq := congrArg (r.cell.etTower p j).toRat e
  rw [map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],
    ← Nat.cast_smul_eq_nsmul ℚ_[p]] at eq
  replace eq := smul_right_injective _ (show (d:ℚ_[p]) ≠ 0 by exact_mod_cast hd) eq
  rw [eq,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp [hy,Int.cast_smul_eq_zsmul]

#print axioms lift_marking
#print axioms reads_of_integer
end AbsoluteHodge.Bridge.Disk.Shore
