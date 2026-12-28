module
public import Bridge.OrbitRealMarkedLocal

/-! Changes of marking act on the primitive class by the exact
arithmetic-system shift, including the Tate twist. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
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

def restricted {a : O.D.family.good} (h : Near P N s) (e : overMark P.M s = a) :
    C(O.D.family.Y a,N.U) := by
  subst a
  exact markedInc h

theorem read_restricted {a : O.D.family.good} (h : Near P N s) (e : overMark P.M s = a)
    (x : F.Middle) : columns P.M Y.m e (markedVec Y h x) =
      pullH ℚ (restricted h e) F.pad.r (N.map x) := by
  subst a
  exact marked_read Y h x

omit [Digit] in
theorem restricted_eq {a : O.D.family.good} (h : Near P N s) (e : overMark P.M s = a)
    (x : O.D.family.Y a) :
    (restricted h e x).val = O.D.family.p.an ratCx x.val := by
  subst a
  rfl

theorem marked_shift (hs : Near P N s) (ht : Near P N t) (d : P.C.W.loc s = P.C.W.loc t)
    (x : F.Middle) :
    (Y.R.shift s t d).val *ᵥ markedVec Y hs x = markedVec Y ht x := by
  have e : overMark P.M s = overMark P.M t := congrArg (parameter P) d
  have k : restricted hs e = markedInc ht :=
    ContinuousMap.ext fun x => Subtype.ext (restricted_eq hs e x)
  apply (columns P.M Y.m (x := t) rfl).injective
  rw [columns_shift P.M Y.m Y.marked.toDefinesArithmeticTransport e rfl d,marked_read,
    read_restricted Y hs e,k]

omit [Digit] [Analytic.Connectivity] [AnalyticMoves] in
theorem unit_vec {W : Hall} {p : ℕ} [Fact p.Prime]
    {J : Type} [Fintype J] [DecidableEq J] (R : HodgeSystem p W J) (q : ℤ)
    (x y : W.Mark) (e : W.loc x = W.loc y) (v : J → ℚ) :
    ((R.tensor (HodgeSystem.tate p W q)).shift x y e).val *ᵥ (fun k => v k.1) =
      fun k => ((R.shift x y e).val *ᵥ v) k.1 := by
  funext ⟨k,⟨⟩⟩
  change ((Groups.glTens (R.shift x y e,(1 : GL Unit ℚ))).val *ᵥ (fun k => v k.1)) (k,()) = _
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Groups.glTens_val]

theorem primitive_shift [AnRegular] (hs : Near P N s) (ht : Near P N t)
    (e : P.C.W.loc s = P.C.W.loc t) (x : subH ℚ F.bdry F.pad.r) :
    (Y.det.V.shift s t e).val *ᵥ markedPrimitive Y hs x = markedPrimitive Y ht x := by
  let v := F.central ℚ F.pad.r x
  change (Y.det.V.shift s t e).val *ᵥ (Y.det.u.β *ᵥ (fun k => markedVec Y hs v k.1)) =
    Y.det.u.β *ᵥ (fun k => markedVec Y ht v k.1)
  rw [Matrix.mulVec_mulVec,commutes Y.det.u s t e,← Matrix.mulVec_mulVec,
    unit_vec,marked_shift Y hs ht e]

end AbsoluteHodge.Bridge.Disk.Layers.Front
