module
public import Bridge.OrbitRealShoreValues

/-! Every root sheet gives a Puiseux branch for the initial finite cover, with ramification index equal to the power used in healing the cover. -/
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
variable {T e B} {x y : C.sky} {a b : Sheets (openPt T e) ((rootChart T e).Cap (enter T e) B)}
namespace SeriesOver
variable (S : SeriesOver T e B x a)

def orig : B →+* ℂ⸨X⸩ := S.g.comp ((rootChart T e).inc (enter T e) B)

theorem branch : Branch (C.setting (base x) x.val.2) e S.orig := by
  have inc (i : C.B) : S.orig (algebraMap C.W.A B i) =
      S.g (algebraMap L F (enter T e i)) :=
    congrArg S.g ((rootChart T e).inc_base (enter T e) B i)
  let m := (LaurentSeries.expand e).toRingHom.comp (C.setting (base x) x.val.2).float
  have id : S.orig.comp (algebraMap C.W.A B) = m := by
    apply C.hom_ext
    · intro i
      have f : enter T e (algebraMap H.A C.B i) = algebraMap H.A L i := by
        unfold enter
        rw [RingHom.comp_apply,PuncturedLineData.toTab_base,Tab.toPow_base]
      refine (inc _).trans ((congrArg (fun t => S.g (algebraMap L F t)) f).trans ((S.atom i).trans ?_))
      change _ = LaurentSeries.expand e ((C.arc (H.loc (base x)).toRingHom Polynomial.X x.val.2).float (algebraMap H.A C.B i))
      rw [PuncturedLineData.arc_base,expand_C]
      rfl
    · have f : enter T e C.w = (rootChart T e).z^(e:ℕ) := by
        unfold enter
        rw [RingHom.comp_apply,PuncturedLineData.toTab_w,map_zero,add_zero,Tab.toPow_z]
      refine (inc _).trans ((congrArg (fun t => S.g (algebraMap L F t)) f).trans ?_)
      change S.g (algebraMap L F ((rootChart T e).z^(e:ℕ))) =
        LaurentSeries.expand e ((C.setting (base x) x.val.2).float C.w)
      rw [map_pow,map_pow,S.coord,setting_single,HahnSeries.single_pow,expand_single]
      simp
  exact DFunLike.congr_fun id

theorem emit : Emits (C.setting (base x) x.val.2) e S.orig (sectionTop T e B a x).toRingHom :=
  fun i => S.reads ((rootChart T e).inc (enter T e) B i)

theorem map_orig (P : SeriesOver T e B y b) (σ : ℂ →+* ℂ)
    (h : ∀ i, σ (H.loc (base x) i) = H.loc (base y) i)
    (f : Follows (C.setting (base x) x.val.2) (C.setting (base y) y.val.2) σ
      (sectionTop T e B a x).toRingHom (sectionTop T e B b y).toRingHom) :
    (mapHom σ).comp S.orig = P.orig := by
  have c := C.conjugate_setting h x.val.2 y.val.2
  have v := S.branch.map c
  have r := T.reports y.property
  obtain ⟨u,hu⟩ := v.emits r
  apply Same.eq
  refine (solution_eq_iff r v hu P.branch P.emit).mp ?_
  exact PP.follows_unique (T.reports x.property) ⟨e,S.orig,S.branch,S.emit,hu⟩ f

end SeriesOver

end AbsoluteHodge.Bridge.Disk.Shore
