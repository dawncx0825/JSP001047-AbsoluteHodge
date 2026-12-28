module
public import Bridge.OrbitRealShoreBranch

/-! Identity on the original cover and coefficient conjugation on the base determine the transported Laurent solution on the whole pullback. Evaluation at the origin therefore commutes with conjugation. -/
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

theorem map_full (P : SeriesOver T e B y b) (σ : ℂ →+* ℂ)
    (h : ∀ i, σ (H.loc (base x) i) = H.loc (base y) i)
    (f : Follows (C.setting (base x) x.val.2) (C.setting (base y) y.val.2) σ
      (sectionTop T e B a x).toRingHom (sectionTop T e B b y).toRingHom) :
    (mapHom σ).comp S.g = P.g := by
  let ℓ := P.g.comp (algebraMap L F)
  have comm : ((mapHom σ).comp S.g).comp (algebraMap L F) = ℓ := by
    apply Tab.extL
    · intro i
      simp only [ℓ,RingHom.comp_apply,S.atom,P.atom,mapHom_C,h]
    · simp only [ℓ,RingHom.comp_apply,S.coord,P.coord,mapHom_single,map_one]
  let u : Sol ℓ F := ⟨(mapHom σ).comp S.g,DFunLike.congr_fun comm⟩
  let v : Sol ℓ F := ⟨P.g,fun _ => rfl⟩
  have id : u = v :=
    ((rootChart T e).pullSol (enter T e) B ℓ).injective
      (Sol.ext (fun i => DFunLike.congr_fun (S.map_orig P σ h f) i))
  exact congrArg Sol.toRingHom id

end SeriesOver

theorem acts_at_zero (heal : (rootChart T e).Healed (enter T e) B) :
    ActsAtZero T e B := by
  intro x y σ h a b f i
  obtain ⟨S⟩ := series_over T e B heal x a
  obtain ⟨P⟩ := series_over T e B heal y b
  rw [← S.at_origin,← P.at_origin,← S.map_full P σ h f,RingHom.comp_apply,coeff_mapHom]

end AbsoluteHodge.Bridge.Disk.Shore
