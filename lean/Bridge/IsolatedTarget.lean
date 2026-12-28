module
public import Bridge.GermTarget
public import Bridge.LineGeneric
public import Bridge.HodgeHolomorphicGerm
public import Bridge.HodgePropagateChart

/-! It suffices to descend isolated points of the Hodge locus on a single
marked sheet of a family over a finite étale cover of an open line.
The variable field k may itself have positive transcendence degree. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing ExtQ
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell
attribute [local instance 2000] IntermediateField.algebra'

def IsolatedDescent : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ k],
    Algebra.trdeg ℚ k < ℵ₀ →
    ∀ (R : Type) [CommRing R] [IsDomain R] (a : k →+* R) [(Sch.spec a).IsAffineCurve],
    a.Smooth → OverLine k a → ∀ (s : k →+* ℂ) [OpenLC ((Sch.spec a).pt s)]
      (Z : QP R) (hZ : Z.Proj) (x : (Sch.spec a).pt s) (p : ℕ)
      (w : (Z.B x.1 ℚ).slice (2*(p:ℤ))),
    complexBetti w.val ∈ (Z.MH x.1).F p →
    ¬ Disk.Nonisolated ((hZ.woven.threaded (Param.spec a s)).transport ℂ)
      (Disk.condition Z (Param.spec a s) (2*(p:ℤ)) p) x (complexBetti w.val) →
    ∃ y : (Sch.spec a).pt (.id k), (Sch.spec a).map s rfl y = x

set_option maxHeartbeats 1300000 in
theorem germs_of_isolated (h : IsolatedDescent) : MarkedLineGerms := by
  intro K _ _ _ _ k _ hfin _ R _ _ a _ ha hl j hj Z hZ Y hs hp e i p v hv
  let s := i.toRingHom.comp k.val.toRingHom
  let σ := Param.spec a s
  let x := (Sch.spec a).map i.toRingHom rfl j
  let w := curveMark (r := k.val) j e i p v
  let : OpenLC ((Sch.spec a).pt s) :=
    inferInstanceAs (OpenLC ((QP.spec a ha).space.pt s))
  have hC := Disk.line_charts hZ s hl
  refine ⟨hC, Disk.germ_of_nonisolated hZ σ (2*(p:ℤ)) p hC (x := x) (complexBetti w.val) ?_⟩
  have hF := marked_hodge (r := k.val) j e i p v hv
  rw [inflateN_emb] at hF
  by_contra hiso
  obtain ⟨y,hy⟩ := h (↥k) hfin R a ha hl s Z hZ x p w hF hiso
  exact no_line_descent hl x (i.injective.comp hj) y hy

theorem lifts_of_isolated [ArchTheory] [HodgePolar] (h : IsolatedDescent) : HasLifts :=
  hasLifts_of_germs (germs_of_isolated h)

theorem isolated_target [ArchTheory] [HodgePolar] (pp : Deep.PP) [pp.Basic]
    (hm : M.Measures (Geometric pp) tateSys B.BAppend) (h : IsolatedDescent) : JSP001047 :=
  basic_target pp hm (lifts_of_isolated h)

end AbsoluteHodge.Bridge
