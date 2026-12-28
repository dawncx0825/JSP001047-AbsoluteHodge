module
public import Bridge.OrbitRealRoute

/-! Continue all Betti columns on the actual universal cover and
identify the monodromy at the chosen point in a single matrix formula. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves
open scoped unitInterval

variable {W : Hall} {X B S : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {P : VanPacket X B} {g : C(S,P.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}
    (D : Projection P g l Y) {n : ℤ}
    {J : Type} [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {R : ArithmeticSystem p W J}
    (m : Marking W J (Cell.single Y) n)
    (hm : m.DefinesArithmeticTransport R)
    {t : S} {x : W.Mark} (e : W.loc x = l t)

def decode : (J → ℚ) →ₗ[ℚ] cohom ℚ (P.Y (g t)) n where
  toFun u := ∑ j, u j • D.read t e (m.b x j)
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' b u := by simp [Finset.smul_sum,smul_smul]

include hm in
theorem shift_read {z : W.Mark} (d : W.loc z = W.loc x) (j : J) :
    D.read t (d.trans e) (m.b z j) =
      ∑ k, (R.shift z x d).val k j • D.read t e (m.b x k) := by
  rw [D.concat d e,hm.shift]
  exact D.linear e (m.b x) _

include hm in
theorem along (r : Path t t) (a : C(↑I,W.Mark)) (ha : ∀ i, W.loc (a i) = l (r i))
    (hs : a 0 = x) (d : W.loc (a 1) = W.loc x) (v : J → ℚ) :
    D.decode m e ((R.shift (a 1) x d).val *ᵥ v) =
      pullH ℚ (P.route (r.map g.continuous)) n (D.decode m e v) := by
  subst x
  have h (j : J) : pullH ℚ (P.route (r.map g.continuous)) n
      (D.read t e (m.b (a 0) j)) =
      ∑ k, (R.shift (a 1) (a 0) d).val k j • D.read t e (m.b (a 0) k) :=
    (D.transport r a ha m j).trans (D.shift_read m hm e d j)
  simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,mulVec,dotProduct,Finset.sum_smul,
    map_sum,map_smul,h,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (v _)]

include hm in
theorem loop (r : Path t t) :
    ∃ (z : W.Mark) (d : W.loc z = W.loc x) (q : Path x z),
      (∀ i, W.loc (q i) = l (r i)) ∧
      ∀ v, D.decode m e ((R.shift z x d).val *ᵥ v) =
        pullH ℚ (P.route (r.map g.continuous)) n (D.decode m e v) := by
  let c := l.comp r.toContinuousMap
  have h0 : c 0 = W.loc x := (congrArg l r.source).trans e.symm
  let a := W.covering.liftPath c x h0
  have ha (i : I) : W.loc (a i) = l (r i) :=
    congrFun (W.covering.liftPath_lifts c x h0) i
  have d : W.loc (a 1) = W.loc x :=
    (ha 1).trans ((congrArg l r.target).trans e.symm)
  have hs : a 0 = x := W.covering.liftPath_zero ..
  exact ⟨a 1,d,⟨a,hs,rfl⟩,ha,D.along m hm e r a ha hs d⟩

end AbsoluteHodge.Bridge.Disk.Projection
