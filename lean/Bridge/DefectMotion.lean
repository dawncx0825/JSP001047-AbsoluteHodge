module
public import Bridge.DefectFixed

/-! A fixed-part criterion invariant under reparametrization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X : QP R} (hX : X.Proj)
  {r s t : R →+* ℂ} {n : ℤ}

abbrev ride (γ : PathQ r s) (v : (X.B r ℂ).slice n) : (X.B s ℂ).slice n :=
  (hX.woven.motionQ ℂ γ).slice n v

theorem ride_trans (γ : PathQ r s) (δ : PathQ s t) (v : (X.B r ℂ).slice n) :
    ride hX δ (ride hX γ v) = ride hX (γ.trans δ) v :=
  Subtype.ext (((hX.woven.transport ℂ).along_trans γ δ v.val).symm)

theorem ride_refl (v : (X.B r ℂ).slice n) :
    ride hX (.refl r) v = v :=
  Subtype.ext (DFunLike.congr_fun (hX.woven.universal.motionQ_refl ℂ r) v.val)

theorem ride_injective (γ : PathQ r s) :
    Function.Injective (ride hX (n := n) γ) :=
  (((hX.woven.motionQ ℂ γ).bijective_iff_slice.mp
    (hX.woven.universal.motionQ_bijective ℂ γ)) n).injective

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → R →+* ℂ} (hf : Continuous f) {x y : A}

def geomFixed (x : A) (v : (X.B (f x) ℂ).slice n) : Prop :=
  ∀ γ : PathQ x x, ride hX (γ.push hf) v = v

def commutesAt (γ : PathQ x y) (v : (X.B (f x) ℂ).slice n) : Prop :=
  ∀ p : ℤ, ride hX (γ.push hf) (defect hX (f x) n p v) =
    defect hX (f y) n p (ride hX (γ.push hf) v)

def fixedPart : Prop :=
  ∀ (x y : A) (γ : PathQ x y) (v : (X.B (f x) ℂ).slice n),
    geomFixed hX hf x v → commutesAt hX hf γ v

theorem ride_push {g : B → A} (hg : Continuous g) {a b : B} (γ : PathQ a b)
    (v : (X.B (f (g a)) ℂ).slice n) :
    ride hX ((γ.push hg).push hf) v = ride hX (γ.push (hf.comp hg)) v := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl

theorem geomFixed_push {g : B → A} (hg : Continuous g) {a : B}
    {v : (X.B (f (g a)) ℂ).slice n} (hv : geomFixed hX hf (g a) v) :
    geomFixed hX (hf.comp hg) a v := fun γ => (ride_push hX hf hg γ v).symm.trans (hv _)

theorem commutesAt_push {g : B → A} (hg : Continuous g) {a b : B} (γ : PathQ a b)
    (v : (X.B (f (g a)) ℂ).slice n)
    (h : commutesAt hX (hf.comp hg) γ v) : commutesAt hX hf (γ.push hg) v := by
  intro p
  rw [ride_push,ride_push]
  exact h p

theorem geomFixed_move {v : (X.B (f x) ℂ).slice n} (hv : geomFixed hX hf x v)
    (γ : PathQ x y) : geomFixed hX hf y (ride hX (γ.push hf) v) := by
  intro δ
  apply ride_injective hX (γ.symm.push hf)
  rw [ride_trans,ride_trans,ride_trans,← PathQ.push_trans,← PathQ.push_trans,
    ← PathQ.push_trans,hv,hv]

end AbsoluteHodge.Bridge.Disk
