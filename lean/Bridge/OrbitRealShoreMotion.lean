module
public import Bridge.OrbitRealShoreLower

/-! Endpoint comparisons through solution sections identify the arithmetic action once the formal value at zero commutes with coefficient conjugation. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

theorem section_walk {H : Hall} {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    (f : C(M,H.Mark)) {B : Type} [CommRing B] [Algebra H.A B] [Module.Finite H.A B]
    [Algebra.Etale H.A B] (u : ∀ x, Sol (H.loc (f x)).toRingHom B)
    (h : ∀ b, Continuous fun x => u x b) (x y : M) :
    (walk (f x) (f y)).sol (u x) = u y := by
  let p := PathConnectedSpace.somePath x y
  rw [walk_eq (Path.Homotopic.Quotient.mk (p.map f.continuous))]
  exact Hall.sol_sail (H.loc.comp f) (Path.Homotopic.Quotient.mk p) u h

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) (e : ℕ+)
    (B : FiniteEtale.{0} C.W.A)
local notation "R" => Tab.R (rootChart T e)
local notation "L" => Tab.L (rootChart T e)
local notation "K" => Tab.Cap (rootChart T e) (enter T e) B
local notation "F" => Tab.Pull (rootChart T e) (enter T e) B

def ActsAtZero : Prop :=
  ∀ (x y : C.sky) (σ : ℂ →+* ℂ) (_ : ∀ i, σ (H.loc (base x) i) = H.loc (base y) i)
    (a b : Sheets (openPt T e) K),
    Follows (C.setting (base x) x.val.2) (C.setting (base y) y.val.2) σ
      (sectionTop T e B a x).toRingHom (sectionTop T e B b y).toRingHom →
    ∀ i : K, σ (a.val (rootZero T e (base x)) i) = b.val (rootZero T e (base y)) i

def centerOf (heal : (rootChart T e).Healed (enter T e) B) (act : ActsAtZero T e B) :
    Center T B := by
  have := heal.etale
  have := heal.finite
  have := ball_connected T e
  have := C.simplyConnected_sky T.cusp
  let E := fiber (atZero T e) K
  let p (x : C.sky) := (value (B := K) (openPt T e) (open_cont T e) (rootTop e x)).trans
    (upper T e B x)
  let r (s : H.Mark) := (value (B := K) (openPt T e) (open_cont T e) (rootZero T e s)).trans
    (lower (atZero T e) K (open_zero T e s))
  refine ⟨E,fun x => (p x).symm.trans (r (base x)),?_,?_⟩
  · intro x y u
    obtain ⟨a,rfl⟩ := (p x).surjective u
    have h : (walk (edge T x) (edge T y)).sol (p x a) = p y a :=
      section_walk T.onSky (sectionTop T e B a) (sectionTop_cont T e B a) x y
    rw [h,Equiv.trans_apply (p y).symm,Equiv.trans_apply (p x).symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    symm
    refine section_walk (ContinuousMap.id H.Mark) (fun s => r s a) ?_ _ _
    exact lower_cont (atZero T e) K (fun s => (H.loc s).toRingHom)
      _ (open_zero T e) (fun s => a.val (rootZero T e s))
      (fun i => (Sol.continuous_apply i).comp H.loc.continuous)
      (fun b => (a.cont b).comp (zero_cont T e))
  · intro x y σ h u v g
    obtain ⟨a,rfl⟩ := (p x).surjective u
    obtain ⟨b,rfl⟩ := (p y).surjective v
    rw [Equiv.trans_apply (p y).symm,Equiv.trans_apply (p x).symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact lower_map (atZero T e) K (open_zero T e _) (open_zero T e _) _ _ σ h
      (act x y σ h a b g)

end AbsoluteHodge.Bridge.Disk.Shore
