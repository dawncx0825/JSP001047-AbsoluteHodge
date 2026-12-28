module
public import Bridge.OrbitRealMarkedPath

/-! The coordinates of a vector at an arbitrary marked point and
their relation to the original gate coordinates. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {W : Hall} {F : Farm} {G : TameFamily F} {K : Cube (Fin F.n) ⥤ SchFT W.A}
    (M : G.Frame K) {J : Type} [Fintype J] (m : Marking W J (single M.main) F.r)

abbrev overMark (M : G.Frame K) := (M.g.comp W.seat).comp W.loc

def columns {x : W.Mark} {a : G.good} (e : overMark M x = a) :
    (J → ℚ) ≃ₗ[ℚ] cohom ℚ (G.Y a) F.r :=
  (m.b x).equivFun.symm.trans ((singleB (W.seat (W.loc x)) ℚ F.r M.main).trans
    (LinearEquiv.ofBijective (pullH ℚ (M.point e) F.r)
      (pullH_bijective _ _ (M.slice.homeo e) _)).symm)

theorem columns_read {x : W.Mark} {a : G.good} (e : overMark M x = a) (v : J → ℚ) :
    pullH ℚ (M.point e) F.r (columns M m e v) =
      singleB (W.seat (W.loc x)) ℚ F.r _ ((m.b x).equivFun.symm v) := by
  let k := LinearEquiv.ofBijective (pullH ℚ (M.point e) F.r)
    (pullH_bijective _ _ (M.slice.homeo e) _)
  exact k.apply_symm_apply _

theorem columns_decode {S : Type} [TopologicalSpace S] {g : C(S,G.good)}
    {l : C(S,W.Pt)} (b : ∀ s, M.g (W.seat (l s)) = g s)
    {x : W.Mark} {t : S} (h : W.loc x = l t) (v : J → ℚ) :
    columns M m ((congrArg (fun z => M.g (W.seat z)) h).trans (b t)) v =
      (tame M.slice b).decode m h v := by
  let e := (congrArg (fun z => M.g (W.seat z)) h).trans (b t)
  apply (pullH_bijective ℚ _ (M.slice.homeo e) F.r).injective
  exact (columns_read M m e v).trans (point_decode M b h m v).symm

theorem columns_path {s t : W.Mark} {a b : G.good}
    (e : overMark M s = a) (h : overMark M t = b)
    (r : Path s t) (v : J → ℚ) :
    pullH ℚ (G.packet.route ((r.map (overMark M).continuous).cast e.symm h.symm)) F.r
      (columns M m e v) = columns M m h v := by
  subst a;subst b
  have k := fun x : W.Mark => (rfl : M.g (W.seat (W.loc x)) = overMark M x)
  exact ((congrArg _ (columns_decode M m (l := W.loc) k (x := s) rfl v)).trans
    ((tame M.slice k).alongVec r m v)).trans
    (columns_decode M m (l := W.loc) k (x := t) rfl v).symm

variable [DecidableEq J] {p : ℕ} [Fact p.Prime] {R : ArithmeticSystem p W J}

theorem columns_shift (hm : m.DefinesArithmeticTransport R)
    {s t : W.Mark} {a : G.good} (e : overMark M s = a) (h : overMark M t = a)
    (st : W.loc s = W.loc t) (v : J → ℚ) :
    columns M m h ((R.shift s t st).val *ᵥ v) = columns M m e v := by
  subst a
  let k := fun x : W.Mark => (rfl : M.g (W.seat (W.loc x)) = overMark M x)
  let D := tame (g := overMark M) (l := W.loc) M.slice k
  have eq (u : J → ℚ) : columns M m h u = D.decode m (t := s) st.symm u :=
    columns_decode M m (l := W.loc) k st.symm u
  rw [eq,columns_decode M m (l := W.loc) k (x := s) (t := s) rfl v]
  have f (j : J) : D.read s rfl (m.b s j) =
      ∑ i, (R.shift s t st).val i j • D.read s st.symm (m.b t i) :=
    D.shift_read m hm st.symm st j
  change D.decode _ _ _ = D.decode _ _ _
  simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,mulVec,dotProduct,Finset.sum_smul,
    f,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (v _)]

end AbsoluteHodge.Bridge.Disk.Projection
