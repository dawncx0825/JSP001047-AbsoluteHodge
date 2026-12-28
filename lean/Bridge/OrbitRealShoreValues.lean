module
public import Bridge.OrbitRealShoreMeromorphic

/-! The same Laurent expansion simultaneously reads the marked solution over the logarithmic sector and the value of the normalized solution at zero. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) (e : ℕ+)
    (B : FiniteEtale.{0} C.W.A)
local notation "R" => Tab.R (rootChart T e)
local notation "L" => Tab.L (rootChart T e)
local notation "K" => Tab.Cap (rootChart T e) (enter T e) B
local notation "F" => Tab.Pull (rootChart T e) (enter T e) B
open LaurentSeries Metric
local notation "rad" => fun s => rootRad (Cage.r C (Hall.loc H s)) e

structure SeriesOver (x : C.sky) (a : Sheets (openPt T e) K) where
  g : F →+* ℂ⸨X⸩
  atom (i : H.A) : g (algebraMap L F (algebraMap H.A L i)) = HahnSeries.C (H.loc (base x) i)
  coord : g (algebraMap L F (rootChart T e).z) = HahnSeries.single 1 1
  reads (i : F) : HasSumAt (g i) (q (x.val.2 / (e:ℕ))) (extendTop T e B a x i)
  at_origin (i : K) : (g (algebraMap K F i)).coeff 0 = a.val (rootZero T e (base x)) i

theorem series_over (heal : (rootChart T e).Healed (enter T e) B)
    (x : C.sky) (a : Sheets (openPt T e) K) : Nonempty (SeriesOver T e B x a) := by
  obtain ⟨u,hu⟩ := sheet_series T e B heal (base x) a
  have pos := rootRad_pos (C.r_pos T.cusp (H.loc (base x))) e
  have atBase (i : H.A) : u (algebraMap R K (algebraMap H.A R i)) =
      HahnSeries.C (H.loc (base x) i) := by
    refine Represents.unique ?_ (Represents.C _) pos
    intro z _ hz
    have r := hu z hz (algebraMap R K (algebraMap H.A R i))
    rw [Sol.commutes,openPt,Tab.ptHom_base] at r
    exact r
  let t := algebraMap R K (rootChart T e).w
  have atZ : u t = HahnSeries.single 1 1 := by
    refine Represents.unique ?_ (Represents.single _ _) pos
    intro z _ hz
    have r := hu z hz (algebraMap R K (rootChart T e).w)
    rw [Sol.commutes,openPt,Tab.ptHom_w] at r
    simpa only [_root_.zpow_one,one_mul] using r
  have unit : IsUnit (u t) := atZ.symm ▸ isUnit_single_one _
  let g : F →+* ℂ⸨X⸩ := IsLocalization.Away.lift t unit
  have eq (i : K) : g (algebraMap K F i) = u i := IsLocalization.Away.lift_eq _ unit _
  have swap (i : R) : g (algebraMap L F (algebraMap R L i)) = u (algebraMap R K i) := by
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R K F,eq]
  refine ⟨g,fun i => ?_,(swap _).trans atZ,fun i => ?_,fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply H.A R L,swap,atBase]
  · refine local_sum t (q_ne _) g (extendTop T e B a x).toRingHom (fun b => ?_) ((eq t).trans atZ) i
    rw [eq,Sol.coe_toRingHom,extendTop_val]
    exact hu _ (rootTop e x).property _
  · rw [eq]
    exact (hasSumAt_zero _).unique (hu 0 (by rw [norm_zero];exact pos) i)

end AbsoluteHodge.Bridge.Disk.Shore
