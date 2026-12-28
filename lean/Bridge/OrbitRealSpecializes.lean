module
public import Bridge.OrbitRealSlopeTrack
public import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundaryProof
public import Bridge.OrbitRealCentralFamily

/-! Injective specialization for the genuine measuring family. The
neighborhood, nonzero parameter and any continuation path can be
retained in addition to the resulting map. -/
@[expose] public noncomputable section
set_option maxHeartbeats 790000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} (P : O.D.Platform H)
    {c : Bubble O.σ} (N : Nearby.Extension F.special F.pad.r)

theorem specializes_at (wl : WeakLefschetz.Compact) (j : Arc.BoundaryJet c)
    (o : 1 ∈ c.safe O.D.good) (U : Set ℂ) (u : U ∈ 𝓝 (0:ℂ)) :
    ∃ z ∈ U, z ≠ 0 ∧ ∃ _L : Passage P N c z,
      ∀ L' : Passage P N c z, Specializes P L'.sp := by
  obtain ⟨W,E,T,t,p,ρ,h,van⟩ := O.D.model_low j wl o
  obtain ⟨z,hz,ne,L,s⟩ := specializes_near P N h wl j o t van U u
  refine ⟨z,hz,ne,L,fun L' => L'.specializes ?_⟩
  intro x y eq
  exact s.faithful (congrArg (pullH ℚ (O.D.family.packet.route L.walk) F.pad.r) eq)

theorem specializes [AnRegular] [Tautness] (wl : WeakLefschetz.Compact)
    (j : Arc.BoundaryJet c) (o : 1 ∈ c.safe O.D.good) :
    ∃ sp : F.Middle →ₗ[ℚ] Ordinary P, Specializes P sp := by
  obtain ⟨N⟩ := extend_special F
  obtain ⟨_,_,_,L,s⟩ := specializes_at P N wl j o univ univ_mem
  exact ⟨L.sp,s L⟩

variable [Digit] [Resolution] [AnRegular] [Poincare]
    [BettiMarkingLaws] [MarkedGeneratorLaws] [ProjectivePolarizations] [GriffithsVariation]

theorem realize_betti (wl : WeakLefschetz.Compact)
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (c : Bubble O.σ), Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe O.D.good ∧ c.val 1 = 0 ∧
        ∀ r : ℕ, r ≠ 0 → ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
          ∀ H : Hall, L ≤ H.E → ∃ (P : O.D.Platform H) (Y : Output O P) (s : LineSource H),
            s = Y.source ∧ s.C = P.C ∧ Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ ∧
              ∃ sp : F.Middle →ₗ[ℚ] Ordinary P, Specializes P sp ∧
                Function.Injective (transfer Y sp) := by
  have wb : WeakLefschetz.Boundary := WeakLefschetz.Boundary.assemblyStep inferInstance inferInstance wl
  obtain ⟨F,e,O,c,⟨j⟩,o,v,go⟩ := realize_ramified wb A hd dim
  refine ⟨F,e,O,c,⟨j⟩,o,v,fun r hr => ?_⟩
  obtain ⟨L,hL,h⟩ := go r hr
  refine ⟨L,hL,fun H le => ?_⟩
  obtain ⟨P,Y,s,e₁,e₂,ok,b⟩ := h H le
  obtain ⟨sp,hsp⟩ := specializes P wl j o
  exact ⟨P,Y,s,e₁,e₂,ok,sp,hsp,b sp hsp⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
