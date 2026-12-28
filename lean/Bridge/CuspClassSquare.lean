module
public import Bridge.CuspLevels

/-! Work entirely on the two integral lattices. Only a single
geometric class on an auxiliary chart is needed for each finite test. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Puiseux IteratedPeriods Etale Cell
open scoped Kronecker
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime] {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    {X : HodgeSystem p H I} {Y : HodgeSystem p C.W J}
    {V : HodgeSystem p C.W K} {A : HodgeSystem p H K}
    {s : H.Mark} {z : ℂ} {d : ℤ}


theorem square_of_classes
    {D : Cell (SchFT H.A)} {E : Cell (SchFT C.W.A)} {a : ℤ} {n : ℕ}
    {m : Marking H (Fin n) D a} {u : Marking C.W J E a}
    {U : HodgeSystem p H (Fin n)}
    (base : m.DefinesArithmeticTransport U.toArithmeticSystem)
    (away : u.DefinesArithmeticTransport Y.toArithmeticSystem)
    (lm : m.Lattice) (lu : u.Lattice) (ι : X.Map U)
    (l : D.Leg (H.port (H.loc s))) (r : E.Leg (C.W.port (C.W.loc (T.atZ s z))))
    (P : Matrix J (Fin n) ℤ)
    (f : (l.cell.etTower p a).Hom (r.cell.etTower p a))
    (agree : ∀ (x : Fin n → (l.cell.etTower p a).Lim) (y : J → (r.cell.etTower p a).Lim),
      (∀ i, (l.cell.etTower p a).toRat (x i) = m.et p s l i) →
      (∀ i, (r.cell.etTower p a).toRat (y i) = u.et p (T.atZ s z) r i) →
      ∀ i, ∃ d : ℕ, d ≠ 0 ∧ ∀ k,
        d • (f.lim (x i)) k = d • ((∑ v, P v i • y v) : (r.cell.etTower p a).Lim) k)
    (extend : ∀ (σ : ℂ ≃+* ℂ) (e : ∀ a, σ (H.loc s a) = H.loc s a)
      (k : ℕ) (v : l.cell.Het (ZMod (p^k)) a),
      CommonClass (C.setting s z) σ.toRingHom r (p^k) a
        (f.f k v) (f.f k (base.ready.transportHet (p^k) a l l (H.via σ.toRingHom e) v))) :
    FiniteSquare T s z X Y (P.map (Int.castRingHom ℚ) * ι.β) := by
  obtain ⟨x,hx⟩ := lift_marking lm l p
  obtain ⟨y,hy⟩ := lift_marking lu r p
  exact ⟨D,E,a,n,m,u,U,base,away,ι,l,r,_,f,rfl,reads_of_integer f P x y hx hy
    (agree x y hx hy),fun σ e b hb k v => (extend σ e k v).transport away.ready hb⟩

#print axioms square_of_classes
end AbsoluteHodge.Bridge.Disk.Shore
