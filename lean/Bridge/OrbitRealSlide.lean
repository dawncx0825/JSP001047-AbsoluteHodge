module
public import Bridge.OrbitRealLines

/-! A family of vertical loops transports its rational Betti monodromy
unchanged along a path in the marking space of the base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : ArithmeticSystem p C.W ι)

theorem slide_orbit (f : C(↑I,C.W.Mark)) {u : C.W.Mark} (e : C.W.loc u = C.W.loc (f 0))
    (γ : Path (f 0) u) (H : C(↑I × ↑I,C.W.Pt))
    (hs : ∀ t, H (0,t) = C.W.loc (f t))
    (ht : ∀ t, H (1,t) = C.W.loc (f t))
    (h0 : ∀ i, H (i,0) = C.W.loc (γ i))
    (h1 : ∀ i, C.baseHom.pt (H (i,1)) = C.baseHom.pt (C.W.loc (f 1))) :
    C.Orbit V (f 1) (V.shift u _ e) := by
  let l := C.W.covering.liftHomotopy H f hs
  have he (i t : I) : C.W.loc (l (i,t)) = H (i,t) :=
    congrFun (C.W.covering.liftHomotopy_lifts H f hs) (i,t)
  have hl (t : I) : l (0,t) = f t := by
    unfold l
    rw [IsCoveringMap.liftHomotopy_apply]
    exact C.W.covering.liftPath_zero .. 
  have eq : (fun i => l (i,0)) = γ := by
    apply C.W.covering.eq_of_comp_eq (l.continuous.comp (continuous_id.prodMk continuous_const))
      γ.continuous (funext fun i => (he i 0).trans (h0 i)) 0
    exact (hl 0).trans γ.source.symm
  have hq : l (1,0) = u := (congrFun eq 1).trans γ.target
  let d (t : I) := (he 1 t).trans (ht t)
  let M (t : I) := V.shift (l (1,t)) (f t) (d t)
  have hc : IsLocallyConstant M := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have hk : Continuous (fun t => (l (1,t),f t)) :=
      (l.continuous.comp (continuous_const.prodMk continuous_id)).prodMk f.continuous
    filter_upwards [hk.continuousAt (x := t) (shift_local V _ _ (d t))] with x hx
    exact hx (d x)
  have hz : M 0 = V.shift u _ e := by
    subst u
    rfl
  refine Cage.orbit_iff_mark.mpr ⟨l (1,1),d 1,
    ⟨⟨fun i => l (i,1),l.continuous.comp (continuous_id.prodMk continuous_const)⟩,hl 1,rfl⟩,
    (hc.apply_eq_of_preconnectedSpace 1 0).trans hz,?_⟩
  intro i
  exact (congrArg C.baseHom.pt (he i 1)).trans (h1 i)

end AbsoluteHodge.Bridge.Disk
