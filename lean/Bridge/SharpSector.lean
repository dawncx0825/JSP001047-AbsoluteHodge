module
public import Bridge.SharpFlat
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 370000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Puiseux Disk.Layers.Front
variable {H : Hall} {C : Cage H} {Y : SchFT C.W.A} {i : ℤ}
    {J : Type} [Fintype J] [DecidableEq J]
    (T : C.TangentialMarking) (m : Marking C.W J (single Y) i)
    {D : Set (Y.X.pt ℂ)} {R : HodgeSystem 2 C.W J}

theorem portion_loop (h : Etale.BettiStiff (single Y))
    (hm : m.DefinesArithmeticTransport R.toArithmeticSystem)
    {s t : C.W.Mark} (d : C.W.loc s = C.W.loc t) (p : Path s t)
    (hp : ∀ r, portion Y D (C.W.loc (p r))) (hs : portion Y D (C.W.loc s))
    (ht : portion Y D (C.W.loc t)) (u : cohom ℚ D i) :
    let v := (readFiber m s).symm (pullH ℚ (toPortion hs) i u)
    (R.shift s t d).val *ᵥ v = v := by
  obtain ⟨v,hv⟩ := portion_path m h p.toContinuousMap hp u
  have ev (r : unitInterval) (w : C.W.Mark) (e : p r = w) (hw : portion Y D (C.W.loc w)) :
      readFiber m w v = pullH ℚ (toPortion hw) i u := by subst w; exact hv r
  have eq := ev 0 s p.source hs
  dsimp only
  rw [← eq,LinearEquiv.symm_apply_apply]
  exact portion_shift m hm d v hs ht u eq (ev 1 t p.target ht)

#print axioms portion_loop

theorem sector_fixed (h : Etale.BettiStiff (single Y))
    (hm : m.DefinesArithmeticTransport R.toArithmeticSystem)
    {r : ℝ} (pos : 0 < r) (small : r ≤ C.r (H.loc H.zero))
    (hd : ∀ z ∈ sector r, portion Y D (C.W.loc (T.atZ H.zero z)))
    {z : ℂ} (hz : z ∈ sector r) (u : cohom ℚ D i) :
    let v := (readFiber m (T.atZ H.zero z)).symm (pullH ℚ (toPortion (hd z hz)) i u)
    (T.mon R.toArithmeticSystem).val *ᵥ v = v := by
  have ok (w : sector r) : C.Good H.zero w.val := lt_of_lt_of_le w.property small
  have good : C.Good H.zero z := ok ⟨z,hz⟩
  have step : z+1 ∈ sector r := by change ‖Puiseux.q (z+1)‖ < r; rw [q_add_one]; exact hz
  have := sector_simplyConnected pos
  let γ := PathConnectedSpace.somePath (⟨z,hz⟩ : sector r) (⟨z+1,step⟩ : sector r)
  let a : C(↥(sector r),C.sky) :=
    ⟨fun w => ⟨(H.zero,w.val),ok w⟩,by fun_prop⟩
  let p := γ.map (T.onSky.comp a).continuous
  rw [T.mon_shift _ good]
  exact portion_loop m h hm (T.loc_step good) p (fun t => hd _ (γ t).property)
    (hd z hz) (hd _ step) u

#print axioms sector_fixed
end AbsoluteHodge.Bridge.Affine.Pencil
