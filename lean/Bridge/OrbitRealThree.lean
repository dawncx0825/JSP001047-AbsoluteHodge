module
public import Bridge.OrbitRealTransverse

/-! The three cycles on the algebraic endpoint give two distinct
restriction maps on the absolute rational cohomology of the pencil. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {t : S} (e : C.W.loc C.W.zero = l t)
    [AnRegular] [Poincare]
    {Y Z W P : SchFT H.A} [Smooth Z.π] [IsProper Z.π] [Smooth W.π] [Smooth P.π]
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)

theorem three [Nonempty (P.pt (H.seat (H.loc H.zero)))]
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ))
    (i j : Z ⟶ Y) (k : W ⟶ Y) (u : P ⟶ Z) (v : P ⟶ W)
    [IsClosedImmersion k.hom] [IsClosedImmersion u.hom]
    (pb : IsPullback u v i k)
    (miss : Disjoint (Set.range j.hom) (Set.range k.hom))
    (dz : ∀ x, Z.π.rdim x = d) (dw : ∀ x, W.π.rdim x = d)
    (dp : ∀ x, P.π.rdim x = 0) :
    ∃ x : cohom ℚ (G.Y (g t)) F.r,
      pullH ℚ (endpoint M b e c i) F.r x ≠ pullH ℚ (endpoint M b e c j) F.r x := by
  let x := H.seat (H.loc H.zero)
  let A := M.slice.baseChange c
  have : Smooth Y.π := A.smooth
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  have dy (y) : Y.π.rdim y = d + d := by rw [A.dim]; omega
  obtain ⟨a,ha⟩ := FiniteSupport.algebraic x i j k u v pb miss dy dz dw dp r
  have eq := C.gate.seatOfEq (C.gate.loc_lift H.zero).symm
  have hm : IsHomeomorph (c.an eq) := (c.pb.anHomeomorph eq).isHomeomorph
  obtain ⟨a,rfl⟩ := (pullH_bijective ℚ _ hm F.r).surjective a
  have e' := (congrArg C.W.loc C.gate_zero).trans e
  have he := M.slice.homeo ((congrArg (fun z => M.g (C.W.seat z)) e').trans (b t))
  obtain ⟨a,rfl⟩ := (pullH_bijective ℚ _ he F.r).surjective a
  refine ⟨a,fun h => ha ?_⟩
  simp only [endpoint,pullH_comp_apply] at h
  exact h

end AbsoluteHodge.Bridge.Disk.Projection
