module
public import Bridge.CuspSpecialization

/-! Arithmetic specialization for a moving central fiber. The two
markings may live on different bases. No common fixed Betti model
or triviality of horizontal monodromy is required. -/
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

/-- Work before Tate twisting and primitive projection. The inclusion
into the central cohomology is rational, with no integrality condition. -/
def FiniteSquare (T : C.TangentialMarking) (s : H.Mark) (z : ℂ)
    (X : HodgeSystem p H I) (Y : HodgeSystem p C.W J) (B : Matrix J I ℚ) : Prop :=
  ∃ (D : Cell (SchFT H.A)) (E : Cell (SchFT C.W.A)) (a : ℤ) (n : ℕ)
    (m : Marking H (Fin n) D a) (u : Marking C.W J E a)
    (U : HodgeSystem p H (Fin n))
    (base : m.DefinesArithmeticTransport U.toArithmeticSystem)
    (away : u.DefinesArithmeticTransport Y.toArithmeticSystem)
    (ι : X.Map U) (l : D.Leg (H.port (H.loc s)))
    (r : E.Leg (C.W.port (C.W.loc (T.atZ s z))))
    (P : Matrix J (Fin n) ℚ)
    (f : (l.cell.etTower p a).Hom (r.cell.etTower p a)),
    P * ι.β = B ∧ ReadsColumns m u l r f P ∧
    ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (H.loc s a) = H.loc s a)
      (b : C.W.Route (C.W.loc (T.atZ s z)) (C.W.loc (T.atZ s z))),
      Transports (C.setting s z) (C.setting s z) σ.toRingHom b →
      ∀ j v, away.ready.transportHet (p^j) a r r b (f.f j v) =
        f.f j (base.ready.transportHet (p^j) a l l (H.via σ.toRingHom k) v)

def projected (q : (Y.tensor (HodgeSystem.tate p C.W d)).Map V) (B : Matrix J I ℚ) :=
  q.β * (B ⊗ₖ (1 : Matrix Unit Unit ℚ))

theorem moving_transport (h : T.Tuning 0 V A) (hs : Function.Injective (H.loc s))
    (hz : C.Good s z) (q : (Y.tensor (HodgeSystem.tate p C.W d)).Map V)
    {B : Matrix J I ℚ} (test : FiniteSquare T s z X Y B)
    (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (A.tr x y r).val * (projected q B).map (algebraMap ℚ ℚ_[p]) =
      (projected q B).map (algebraMap ℚ ℚ_[p]) *
        ((X.tensor (HodgeSystem.tate p H d)).tr x y r).val := by
  obtain ⟨D,E,a,n,m,u,U,base,away,ι,l,t,P,f,eq,read,compat⟩ := test
  refine projected_transport (R:=X) (A:=A) (V:=V) h.reach hs hz q B ?_ x y r
  intro σ k b hb
  have tr := transport_betti base away (H.via σ.toRingHom k) b f read (compat σ k b hb)
  rw [← eq,Matrix.map_mul,← Matrix.mul_assoc,tr,Matrix.mul_assoc,ι.ar,Matrix.mul_assoc]

#print axioms moving_transport
end AbsoluteHodge.Bridge.Disk.Shore
