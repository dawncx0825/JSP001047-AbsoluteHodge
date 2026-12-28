module
public import Bridge.CuspClass
public import Bridge.OrbitRealShoreTune

/-! Return arbitrarily small finite-level comparisons to the same
marked fiber. There is no uniform lower bound on the chart radii. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Paired
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open IteratedPeriods.Etale EtSite Cell Site
set_option maxHeartbeats 1700000

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking)
    {s : H.Mark} {z w : ℂ} {σ : ℂ →+* ℂ}

local notation "pt" => fun t => C.W.loc (T.atZ s t)

theorem slide (hz : C.Good s z) (hw : C.Good s w) (k : ∀ t, σ (H.loc s t) = H.loc s t)
    {r : C.W.Route (pt z) (pt z)} {p : C.W.Route (pt w) (pt w)}
    (hr : Transports (C.setting s z) (C.setting s z) σ r)
    (hp : Transports (C.setting s w) (C.setting s w) σ p) :
    r.trans (walk (T.atZ s z) (T.atZ s w)) = (walk (T.atZ s z) (T.atZ s w)).trans p := by
  let x : C.sky := ⟨(s,z),hz⟩
  let y : C.sky := ⟨(s,w),hw⟩
  let D := centers T
  have h := Matches.motion D x y
  change Matches D (x := x) (y := y) (walk s s) _ at h
  rw [walk_self] at h
  have a := Matches.trans D (Matches.algebraic D (x := x) (y := x) k hr) h
  have b := Matches.trans D h (Matches.algebraic D (x := y) (y := y) k hp)
  rw [FPath.trans_refl] at a
  rw [FPath.refl_trans] at b
  exact Matches.unique D a b

theorem return_to {A : Cell (SchFT C.W.A)} (h : LisseCohomology A)
    {N : ℕ} [NeZero N] {i : ℤ} (hz : C.Good s z) (hw : C.Good s w)
    (k : ∀ t, σ (H.loc s t) = H.loc s t)
    (l : A.Leg (C.W.port (pt z))) (m : A.Leg (C.W.port (pt w)))
    {u v : l.cell.Het (ZMod N) i}
    (step : ∀ r : C.W.Route (pt z) (pt z),
      Transports (C.setting s z) (C.setting s z) σ r → h.transportHet N i l l r u = v)
    (p : C.W.Route (pt w) (pt w)) (hp : Transports (C.setting s w) (C.setting s w) σ p) :
    h.transportHet N i m m p (h.transportHet N i l m (walk (T.atZ s z) (T.atZ s w)) u) =
      h.transportHet N i l m (walk (T.atZ s z) (T.atZ s w)) v := by
  obtain ⟨r,hr⟩ := PP.transports_route (C.conjugate_setting k z z) (T.reports hz) (T.reports hz)
  rw [← h.transportHet_trans_apply N i l m m, ← slide T hz hw k hr hp]
  exact (h.transportHet_trans_apply N i l l m r _ u).trans
    (congrArg (h.transportHet N i l m (walk (T.atZ s z) (T.atZ s w))) (step r hr))

#print axioms return_to
end AbsoluteHodge.Bridge.Disk.Shore.Paired
