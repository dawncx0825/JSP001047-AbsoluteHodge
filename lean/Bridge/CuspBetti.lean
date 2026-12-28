module
public import Bridge.CuspTransport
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


/-- Integral lifts of the marked columns, compared level by level.
No torsion freeness is assumed. -/
def ReadsColumns (m : Marking H I C i) (n : Marking G J D j)
    (l : C.Leg (H.port (H.loc s))) (r : D.Leg (G.port (G.loc t)))
    (F : (l.cell.etTower p i).Hom (r.cell.etTower p j)) (B : Matrix J I ℚ) : Prop :=
  ∀ u, ∃ (x : (l.cell.etTower p i).Lim) (y : (r.cell.etTower p j).Lim),
    (l.cell.etTower p i).toRat x = m.et p s l u ∧
    (r.cell.etTower p j).toRat y = ∑ v, (algebraMap ℚ ℚ_[p]) (B v u) • n.et p t r v ∧
    ∀ k, F.f k (x k) = y k

theorem transport_betti (a : m.DefinesArithmeticTransport X) (b : n.DefinesArithmeticTransport Y)
    (g : H.Route (H.loc s) (H.loc s)) (h : G.Route (G.loc t) (G.loc t))
    (F : (l.cell.etTower p i).Hom (r.cell.etTower p j))
    {B : Matrix J I ℚ} (read : ReadsColumns m n l r F B)
    (sq : ∀ k z, b.ready.transportHet (p^k) j r r h (F.f k z) =
      F.f k (a.ready.transportHet (p^k) i l l g z)) :
    (Y.tr t t h).val * B.map (algebraMap ℚ ℚ_[p]) =
      B.map (algebraMap ℚ ℚ_[p]) * (X.tr s s g).val := by
  refine transport_columns a b g h F _ (fun u => ?_) sq
  obtain ⟨x,y,hx,hy,levels⟩ := read u
  have eq : F.lim x = y := ATower.Lim.ext levels
  exact (congrArg F.rat hx.symm).trans ((ATower.Hom.rat_toRat F _).trans
    ((congrArg (r.cell.etTower p j).toRat eq).trans hy))

#print axioms transport_betti
end AbsoluteHodge.Bridge.Disk.Shore
