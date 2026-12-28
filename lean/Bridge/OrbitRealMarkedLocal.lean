module
public import Bridge.OrbitRealMarkedVector

/-! A common ambient extension gives constant Betti coordinates
along any path of markings staying in the prescribed tube. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (Y : Output O P)
    {N : Nearby.Extension F.special F.pad.r}
    {s t : P.C.W.Mark}

def Near (P : O.D.Platform H) (N : Nearby.Extension F.special F.pad.r) (s : P.C.W.Mark) :=
  ∀ y : O.D.family.Y (overMark P.M s), O.D.family.p.an ratCx y.val ∈ N.U

def markedInc (h : Near P N s) : C(O.D.family.Y (overMark P.M s),N.U) :=
  ⟨fun y => ⟨_,h y⟩,((O.D.family.p.an ratCx).continuous.comp continuous_subtype_val).subtype_mk _⟩

def markedVec (h : Near P N s) : F.Middle →ₗ[ℚ] (Fin Y.rank → ℚ) :=
  (columns P.M Y.m (x := s) rfl).symm.toLinearMap ∘ₗ
    pullH ℚ (markedInc h) F.pad.r ∘ₗ N.map

def markedPrimitive [AnRegular] (h : Near P N s) :
    subH ℚ F.bdry F.pad.r →ₗ[ℚ] (Fin Y.det.n → ℚ) :=
  Y.det.u.β.mulVecLin ∘ₗ LinearMap.funLeft ℚ ℚ (@Prod.fst (Fin Y.rank) Unit) ∘ₗ
    markedVec Y h ∘ₗ F.central ℚ F.pad.r

theorem marked_read (h : Near P N s) (x : F.Middle) :
    columns P.M Y.m (x := s) rfl (markedVec Y h x) =
      pullH ℚ (markedInc h) F.pad.r (N.map x) :=
  (columns P.M Y.m (x := s) rfl).apply_symm_apply _

theorem marked_const (hs : Near P N s) (ht : Near P N t) (a : Path s t)
    (ha : ∀ i, Near P N (a i)) : markedVec Y hs = markedVec Y ht := by
  let r := a.map (overMark P.M).continuous
  let v : C(O.D.family.packet.probe r.toContinuousMap,N.U) :=
    ⟨fun y => ⟨_,ha y.val.2 ⟨y.val.1,y.property⟩⟩,
      ((O.D.family.p.an ratCx).continuous.comp continuous_subtype_val.fst).subtype_mk _⟩
  refine LinearMap.ext fun x => ?_
  apply (columns P.M Y.m (x := t) rfl).injective
  rw [← columns_path P.M Y.m rfl rfl a,marked_read,marked_read]
  have e := via_return r (P := O.D.family.packet) (pullH ℚ v F.pad.r (N.map x))
  rw [← pullH_comp_apply ℚ v,← pullH_comp_apply ℚ v] at e
  exact e

theorem primitive_const [AnRegular] (hs : Near P N s) (ht : Near P N t) (a : Path s t)
    (ha : ∀ i, Near P N (a i)) : markedPrimitive Y hs = markedPrimitive Y ht := by
  rw [markedPrimitive,markedPrimitive,marked_const Y hs ht a ha]

end AbsoluteHodge.Bridge.Disk.Layers.Front
