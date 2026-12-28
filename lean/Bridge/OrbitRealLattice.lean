module
public import Bridge.OrbitRealLocal
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison

/-! Choose an integral Betti marking and match the index of a given
de Rham frame. Both ranks are computed on the same complex fiber. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {i : ℤ}
    [CohomologyFiberLaws]

include hY in
theorem matched_frame (hf : HasFrame Y i) {n : ℕ}
    (m : Marking W (Fin n) (Cell.single (asSFT Y)) i) :
    Nonempty (Module.Basis (Fin n) W.A ((Cell.single (asSFT Y)).HN i)) := by
  obtain ⟨k,⟨d⟩⟩ := hf
  let s := markEval W W.zero
  have h := (geometric_source Y hY).compatible.bundle i
  obtain ⟨r,hr,H⟩ := h.local_basis s (m.b W.zero)
  obtain ⟨a⟩ := H (actualFiber_cart Y s) (isUnit_iff_ne_zero.mpr hr)
  let := s.toAlgebra
  obtain ⟨e,-⟩ := (h.bc (actualFiber_cart Y s)).exists_equiv rfl
  have eq : k = n := by
    have he := (Module.finrank_eq_card_basis ((d.baseChange ℂ).map e)).symm.trans
      (Module.finrank_eq_card_basis a)
    simpa only [Fintype.card_fin] using he
  subst k
  exact ⟨d⟩

variable [BettiMarkingLaws] [MarkedGeneratorLaws]

include hY in
theorem lattice_panel (hf : HasFrame Y i) :
    ∃ (n : ℕ) (m : Marking W (Fin n) (Cell.single (asSFT Y)) i)
      (d : Module.Basis (Fin n) W.A ((Cell.single (asSFT Y)).HN i)) (X : Panel 2 W (Fin n)),
      m.Lattice ∧ m.DefinesPeriodFrame d X ∧ X.Geo ∧ X.toArithmeticSystem.Integral ∧
      X.toArithmeticSystem.BettiIntegral := by
  have src := geometric_source Y hY
  obtain ⟨n,m,hl⟩ := BettiMarkingLaws.lattice W (BettiMarkingLaws.solid src.compatible) i
  obtain ⟨d⟩ := matched_frame hY hf m
  obtain ⟨X,hX,-⟩ := MarkedGeneratorLaws.panel 2 src.compatible m d
  exact ⟨n,m,d,X,hl,hX,⟨_,_,m,d,src,hX⟩,BettiMarkingLaws.integral hX.toDefinesArithmeticTransport hl⟩

end AbsoluteHodge.Bridge.Disk
