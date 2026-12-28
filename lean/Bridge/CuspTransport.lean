module
public import Bridge.OrbitRealShoreLift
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

/-- Read a square of finite-level maps on the two marked rational fibers.
The finite maps are taken before projection to the primitive part. -/
theorem transport_columns
    (a : m.DefinesArithmeticTransport X) (b : n.DefinesArithmeticTransport Y)
    (g : H.Route (H.loc s) (H.loc s)) (h : G.Route (G.loc t) (G.loc t))
    (F : (l.cell.etTower p i).Hom (r.cell.etTower p j))
    (B : Matrix J I ℚ_[p])
    (col : ∀ u, F.rat (m.et p s l u) = ∑ v, B v u • n.et p t r v)
    (sq : ∀ k z, b.ready.transportHet (p^k) j r r h (F.f k z) =
      F.f k (a.ready.transportHet (p^k) i l l g z)) :
    (Y.tr t t h).val * B = B * (X.tr s s g).val := by
  let A := a.ready.transportTower p i l l g
  let E := b.ready.transportTower p j r r h
  have eq : E.comp F = F.comp A := ATower.Hom.ext sq
  let := BettiMarkingLaws.holds
  obtain ⟨e,he,_⟩ := BettiMarkingLaws.basis p n t r
  ext v u
  have f := congrArg (fun K => ATower.Hom.rat K (m.et p s l u)) eq
  change (E.comp F).rat _ = (F.comp A).rat _ at f
  rw [ATower.Hom.comp_rat,ATower.Hom.comp_rat,LinearMap.comp_apply,LinearMap.comp_apply,
    col,show A.rat (m.et p s l u) = _ from a.tr s s g l l u] at f
  have fe (x) : E.rat (n.et p t r x) = _ := b.tr t t h r r x
  simp only [map_sum,map_smul,fe,col] at f
  rw [← he] at f
  have z := congrArg (e.coord v) f
  simp [map_sum, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    mul_apply, mul_comm] at z ⊢
  exact z

#print axioms transport_columns
end AbsoluteHodge.Bridge.Disk.Shore
