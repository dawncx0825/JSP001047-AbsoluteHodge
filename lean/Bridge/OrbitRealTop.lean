module
public import Bridge.OrbitRealCyclePull
public import OAI.NumberTheory.Transcendence.Geo.PD.An
public import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-! The one-dimensional comparison system used for a cycle restriction
is obtained from actual integral markings and the top trace at the
chosen complex point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies

variable {H : Hall} {Z : SchFT H.A} {r : ℕ}
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    [Smooth Z.π] [IsProper Z.π] [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]

theorem top_rail (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n = 2*(r:ℤ))
    (hd : ∀ x, Z.π.rdim x = r) (hz : Compatible (single Z)) :
    ∃ (k : Marking H Unit (single Z) n) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral := by
  subst n
  let x := H.seat (H.loc H.zero)
  let : CompactSpace (Z.pt x) := Z.π.compactSpace_an x
  have h : Analytic.PureDim (Z.pt x) r := fun y => hd _ ▸ Z.π.hasDim_an y
  let e := LinearEquiv.ofBijective (compactTrace ℚ (Z.pt x) r)
    (compactTrace_bijective ℚ (Z.bettiRegular x) h)
  let b := (Module.Basis.singleton Unit ℚ).map
    (e.symm.trans (singleB x ℚ (2*(r:ℤ)) Z).symm)
  have stiff := BettiMarkingLaws.solid hz
  obtain ⟨m,_,_⟩ := BettiMarkingLaws.marking stiff H.zero b
  obtain ⟨k,hk⟩ := BettiMarkingLaws.lattice_same stiff m
  obtain ⟨T,ht,_⟩ := MarkedGeneratorLaws.rail p hz k
  exact ⟨k,T,ht,hk,BettiMarkingLaws.integral ht.toDefinesArithmeticTransport hk⟩

end AbsoluteHodge.Bridge.Disk
