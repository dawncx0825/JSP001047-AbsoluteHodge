module
public import Bridge.CuspBetti
public import Bridge.OrbitRealShoreSeed

/-! Finite comparison through the entire central fiber before either projection. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [AnRegular]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} {Y : Output O P}
    {N : Nearby.Extension F.special F.pad.r} {T : P.C.TangentialMarking}
    {K : Type} [Fintype K] [DecidableEq K]
    {X : HodgeSystem Digit.val H K} {A : HodgeSystem Digit.val H (Fin Y.det.n)}

namespace CuspMap
open scoped Kronecker
variable (S : CuspMap Y N T) (e : (K → ℚ) ≃ₗ[ℚ] subH ℚ F.bdry F.pad.r)


open Shore IteratedPeriods Etale

/-- The finite square lives on full middle cohomology. The map into the
central fiber may involve rational denominators. Only its composite
with the full specialization has to match the geometric columns. -/
def CentralComparison (X : HodgeSystem Digit.val H K) (p : Thin P.C S.ε) : Prop :=
  ∃ (C : Cell (SchFT H.A)) (a : ℤ) (n : ℕ) (m : Marking H (Fin n) C a)
    (U : HodgeSystem Digit.val H (Fin n))
    (base : m.DefinesArithmeticTransport U.toArithmeticSystem) (ι : X.Map U)
    (l : C.Leg (H.port (H.loc p.val.1)))
    (r : (single P.M.main).Leg (P.C.W.port (P.C.W.loc (blade T S.ε p))))
    (B : Matrix (Fin Y.rank) (Fin n) ℚ)
    (f : (l.cell.etTower Digit.val a).Hom (r.cell.etTower Digit.val F.pad.r)),
    B * ι.β = S.raw e p ∧
    ReadsColumns m Y.m l r f B ∧
    ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (H.loc p.val.1 a) = H.loc p.val.1 a)
      (b : P.C.W.Route (P.C.W.loc (blade T S.ε p)) (P.C.W.loc (blade T S.ε p))),
      Transports (P.C.setting p.val.1 p.val.2) (P.C.setting p.val.1 p.val.2) σ.toRingHom b →
      ∀ j z, Y.marked.ready.transportHet (Digit.val^j) F.pad.r r r b (f.f j z) =
        f.f j (base.ready.transportHet (Digit.val^j) a l l (H.via σ.toRingHom k) z)

theorem arithmetic_of_central (h : T.Tuning 0 Y.det.V A)
    (p : Thin P.C S.ε) (hs : Function.Injective (H.loc p.val.1))
    (test : S.CentralComparison e X p)
    (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (A.tr x y r).val * (S.columns (index e)).map (algebraMap ℚ ℚ_[Digit.val]) =
      (S.columns (index e)).map (algebraMap ℚ ℚ_[Digit.val]) *
      ((X.tensor (HodgeSystem.tate Digit.val H d)).tr x y r).val := by
  obtain ⟨C,a,n,m,U,base,ι,l,q,B,f,eq,read,compat⟩ := test
  apply S.arithmetic e h p hs _ x y r
  intro σ k b hb
  have tr := transport_betti base Y.marked.toDefinesArithmeticTransport
    (H.via σ.toRingHom k) b f read (compat σ k b hb)
  rw [← eq,Matrix.map_mul,← Matrix.mul_assoc,tr,Matrix.mul_assoc,ι.ar,Matrix.mul_assoc]

#print axioms arithmetic_of_central
end CuspMap
end AbsoluteHodge.Bridge.Disk.Layers.Front
