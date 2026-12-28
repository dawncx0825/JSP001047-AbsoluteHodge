module
public import Bridge.LineTarget
public import Bridge.HodgePropagateEquations

/-! The local geometric input is a germ at the marked point itself.
There is no quantification over other choices of the initial embedding. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell
attribute [local instance 2000] IntermediateField.algebra'

open OAI.NumberTheory.BirchSwinnertonDyer Sing ExtQ

section
variable {R : Type} [CommRing R] {X : QP R} {k K : Type} [Field k] [Field K]
    {b : k →+* R} {r : k →+* K} (j : (Sch.spec b).pt r) (t : K →+* ℂ)
    (p : ℕ) (v : ((X.bc j.1).B t ℚ).slice (2*(p:ℤ))) (h : X.Proj)

def ChartGerm (ha : b.Smooth) : Prop :=
  letI : OpenLC ((Sch.spec b).pt (t.comp r)) :=
    inferInstanceAs (OpenLC ((QP.spec b ha).space.pt (t.comp r)))
  let σ := Param.spec b (t.comp r)
  Disk.HasCharts X σ ∧ Disk.Germ ((h.woven.threaded σ).transport ℂ)
    (Disk.condition X σ (2*(p:ℤ)) p) ((Sch.spec b).map t rfl j) (complexBetti v.val)

set_option maxHeartbeats 1300000 in
theorem returns_of_germ (ha : b.Smooth) (hg : ChartGerm j t p v h ha) :
    HodgeReturns j t p v h := by
  let : OpenLC ((Sch.spec b).pt (t.comp r)) :=
    inferInstanceAs (OpenLC ((QP.spec b ha).space.pt (t.comp r)))
  let σ := Param.spec b (t.comp r)
  let T := h.woven.threaded σ
  intro γ
  rw [inflateN_emb]
  change complexBetti (T.motionQ ℚ γ v.val) ∈ _
  unfold complexBetti
  rw [← T.motionQ_bCoeff]
  let x := (Sch.spec b).map t rfl j
  have d : (X.B (σ x) ℚ).Deg (2*(p:ℤ)) v.val := DG.mem_slice.mp v.property
  exact Disk.propagate h σ (2*(p:ℤ)) p hg.1 (x := x) (complexBetti v.val) ((bCoeff _ _).deg₀ d) hg.2 γ

end

def MarkedLineGerms : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℚ K]
    (k : IntermediateField ℚ K) [IsAlgClosed k],
    Algebra.trdeg ℚ k < ℵ₀ → Algebra.trdeg k K = 1 →
    ∀ (R : Type) [CommRing R] [IsDomain R] (a : (↥k) →+* R) [(Sch.spec a).IsAffineCurve],
    ∀ (ha : a.Smooth), OverLine (↥k) a → ∀ (j : (Sch.spec a).pt k.val.toRingHom), Function.Injective j.1 →
    ∀ (Z : QP R) (hZ : Z.Proj) (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
      (e : Z.bc j.1 ≅ asQP Y hs hp) (i : K →ₐ[ℚ] ℂ) (p : ℕ)
      (v : Betti (Cell.single Y) (2*(p:ℤ)) i), Hodge Y p i v →
    ChartGerm j i.toRingHom p (curveMark (r := k.val) j e i p v) hZ ha

theorem returns_of_germs (hg : MarkedLineGerms) : MarkedLineReturns := by
  intro K _ _ _ _ k _ h hd R _ _ a _ ha hl j hj Z hZ Y hs hp e i p v hv
  exact returns_of_germ j i.toRingHom p _ hZ ha (hg K k h hd R a ha hl j hj Z hZ Y hs hp e i p v hv)

theorem hasLifts_of_germs [ArchTheory] [HodgePolar] (hg : MarkedLineGerms) : HasLifts :=
  hasLifts_of_returns (returns_of_germs hg)

end AbsoluteHodge.Bridge
