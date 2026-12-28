module
public import Bridge.TateRows
public import Bridge.GenericPass
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


variable {D : Hall}

def numberPoint (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Hall where
  E := E
  A := E
  smooth := {}
  geometric F _ _ := (Algebra.TensorProduct.lid E F).injective.isDomain _
  a := ⟨algebraMap E ℂ, fun _ => rfl⟩

theorem from_point (W : Hall) : ∃ f : Pass W (numberPoint W.E), f.Pointed := by
  let g : Hom W (numberPoint W.E) := ⟨algebraMap W.E W.A, le_rfl, fun _ => rfl⟩
  have a : g.Anchored := Sol.ext fun i => W.a.commutes i
  obtain ⟨f,_,h⟩ := a.exists_pointed
  exact ⟨f,h⟩

theorem change_piece {S : SchFT W.A} {i : ℤ} {A : HodgeSystem 2 W I}
    (h : Piece S i A) (f : Pass D W) : Piece (S.baseChange (Sp.map f.ψ)) i (A.pull f) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨n,m,R,r⟩ := chooseRail W 2 _ i h.1
  have hc := Cell.Along.isCart_singleCart (S.cart (Sp.map f.ψ))
  obtain ⟨b,k⟩ := BettiMarkingLaws.pull m f _ hc
  have u := MarkedGeneratorLaws.rail_pull h.1 hc k r
  exact smaller (Piece.of_rail (h.1.pull hc) u) ((h.2 n m R r).pull f)

theorem change_line {S : SNC W.A} {i j : ℤ}
    (h : Piece S.U i (line W j)) (f : Pass D W) :
    Piece (S.baseChange (Sp.map f.ψ)).U i (line D j) := by
  have v := change_piece h f
  simp only [line,HodgeSystem.tate,HodgeSystem.pull_powers] at v
  exact v

theorem change_dim {S : SNC W.A} (h : PureInterior S) (f : Pass D W) :
    PureInterior (S.baseChange (Sp.map f.ψ)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun y => (Scheme.Hom.rdim_baseChange (S.U.cart (Sp.map f.ψ)).pb y).trans (hd _)⟩

theorem Generator.pull {i : ℤ} (h : Generator W i) (f : Pass D W) : Generator D i := by
  obtain ⟨S,d,a,b⟩ := h
  exact ⟨S.baseChange (Sp.map f.ψ),change_dim d f,change_line a f,change_line b f⟩

theorem DualPiece.pull {X : Panel 2 W I} {p : ℕ} (h : DualPiece X p) (f : Pass D W) :
    DualPiece (X.pull f) p := by
  obtain ⟨S,q,m,M,d,u,a,b⟩ := h
  refine ⟨S.baseChange (Sp.map f.ψ),q,m,M.pull f,change_dim d f,change_line u f,
    change_piece a f,?_⟩
  have k := b.pull f
  simp only [line,HodgeSystem.tate,HodgeSystem.pull_powers,HodgeSystem.pull_tensor,
    HodgeSystem.pull_dual] at k
  exact k

#print axioms from_point
#print axioms Generator.pull
#print axioms DualPiece.pull
end AbsoluteHodge.Bridge.RankTest.Tate
