module
public import Bridge.TateGenerator
public import Bridge.AffineProjective
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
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



open Cell Betti
variable {X : Panel 2 W I} {p : ℕ}

theorem unit_any (W : Hall) : Piece (SFT.base (Sp W.A)) 0 (line W 0) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨f,_⟩ := from_point W
  have h := ground (K := W.E)
  obtain ⟨n,m,R,r⟩ := chooseRail (numberPoint W.E) 2 _ 0 h.1
  have hc := Cell.Along.isCart_singleCart (SFT.Cart.base (Sp.map f.ψ))
  obtain ⟨b,k⟩ := BettiMarkingLaws.pull m f _ hc
  have u := MarkedGeneratorLaws.rail_pull h.1 hc k r
  have a := smaller (Piece.of_rail (h.1.pull hc) u) ((h.2 n m R r).pull f)
  simp only [line,HodgeSystem.tate,HodgeSystem.pull_powers] at a
  exact a

theorem zero_piece [IsEmpty I] (X : Panel 2 W I) (p : ℕ) : DualPiece X p := by
  obtain ⟨S,d,u,_⟩ := degree_one W
  refine ⟨S,0,FI.of Unit,line W 0,d,u,by simpa using u,?_⟩
  let f : (X.toHodgeSystem.tensor (line W p)).dual.Map
      ((line W 0).tensor (line W (0:ℕ))) := 0
  have h : f.Mono := fun _ _ _ => Subsingleton.elim _ _
  exact h.sq

omit [Fintype I] [DecidableEq I] in
theorem marked_nonempty {Y : SchFT W.A} {i : ℤ} [Nonempty I]
    (m : Marking W I (single Y) i) (s : W.Mark) :
    Nonempty (Y.pt (W.seat (W.loc s))) := by
  by_contra! h
  have : IsEmpty (Y.pt (W.seat (W.loc s))) := h
  have t := (singleB (W.seat (W.loc s)) ℚ i Y).injective.subsingleton
  obtain ⟨j⟩ := ‹Nonempty I›
  exact (m.b s).ne_zero j (t.elim _ _)

#print axioms unit_any
#print axioms zero_piece
#print axioms marked_nonempty
end AbsoluteHodge.Bridge.RankTest.Tate
