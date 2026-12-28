module
public import Bridge.OrbitRealShoreAway

/-! A common solution sheet gives an ordinary solution at each logarithmic mark. Each of these evaluations is bijective and varies continuously. -/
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

def atPunct (x : C.sky) :
    Sol (punctPt T e x) F ≃ Sol (openPt T e (rootTop e x)) K :=
  removeZero (rootChart T e).w
    (fun a => Tab.ptHomL_R (rootChart T e) (H.loc (base x)).toRingHom
      (q (x.val.2 / (e:ℕ))) (open_ok T e (rootTop e x))
      (isUnit_iff_ne_zero.mpr (q_ne _)) a) _ _

def upper (x : C.sky) :
    Sol (openPt T e (rootTop e x)) K ≃ Sol (C.W.loc (edge T x)).toRingHom B :=
  (atPunct T e B x).symm.trans (((rootChart T e).pullSol (enter T e) B (punctPt T e x)).trans
    (adjust (punct_edge T e x) B))

abbrev sectionTop (a : Sheets (openPt T e) K) (x : C.sky) :=
  upper T e B x (a.val (rootTop e x))

abbrev extendTop (a : Sheets (openPt T e) K) (x : C.sky) :=
  (atPunct T e B x).symm (a.val (rootTop e x))

theorem extendTop_val (a : Sheets (openPt T e) K) (x : C.sky) (b : K) :
    extendTop T e B a x (algebraMap K F b) = a.val (rootTop e x) b :=
  DFunLike.congr_fun ((atPunct T e B x).apply_symm_apply (a.val (rootTop e x))) b

theorem extendTop_cont (a : Sheets (openPt T e) K) (b : F) :
    Continuous (fun x => extendTop T e B a x b) := by
  refine family_localize (Submonoid.powers (algebraMap R K (rootChart T e).w))
    (fun x => (extendTop T e B a x).toRingHom) Continuous (fun _ _ => Continuous.div)
    (fun i => ?_) b
  exact ((a.cont i).comp (top_cont e)).congr fun x => (extendTop_val T e B a x i).symm

theorem sectionTop_cont (a : Sheets (openPt T e) K) (b : B) :
    Continuous (fun x => sectionTop T e B a x b) :=
  extendTop_cont T e B a ((rootChart T e).inc (enter T e) B b)

end AbsoluteHodge.Bridge.Disk.Shore
