module
public import Bridge.OrbitRealTrialSurj
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamCultivation

/-! The good principal open can be chosen to contain the center.
The pencil and tame-family construction below adapts FamTrial.exists_q
and FamCultivation to retain this extra property of the polynomial. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti WeakLefschetz
open Analytic Pencil

variable {F : Farm} {σ : Type} [Fintype σ]

structure Centered (A : Trial F σ) where
  q : Poly σ
  ne : q ≠ 0
  regular : ∀ x, IsUnit (Sp.raw q (A.f x)) → A.GoodAt x
  zero : Sp ℚ ⟶ P σ
  at_zero : ∀ y, IsUnit (Sp.raw q (zero y))
  coord : ∀ i, zero.rawMap (P.s i) = 0
  last : zero.rawMap (P.t σ) = 0

theorem centered (A : Trial F σ) : Nonempty (Centered A) := by
  obtain ⟨u,hs,ht⟩ := P.exists_map' (σ := σ) (𝟙 (Sp ℚ))
    (fun _ => (Sp ℚ).regOn_zero _) ((Sp ℚ).regOn_zero _)
  let o : Sp ℚ := IsLocalRing.closedPoint ℚ
  have hz : Seed.Center P.s (P.t σ) (u o) := by
    refine ⟨fun j => ?_,?_⟩
    · rw [← Scheme.Hom.isUnit_rawMap,hs,Pi.zero_apply]
      exact not_isUnit_zero
    · rw [← Scheme.Hom.isUnit_rawMap,ht,Pi.zero_apply]
      exact not_isUnit_zero
  have op := (A.f.isClosedMap _ A.isOpen_goodAt.isClosed_compl).isOpen_compl
  obtain ⟨_,⟨q,rfl⟩,mem,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := u o) (by rintro ⟨x,h,e⟩; exact h (A.goodAt_center x (.inr (e.symm ▸ hz)))) op
  refine ⟨q,fun e => mem (e.symm ▸ (u o).asIdeal.zero_mem),fun x hx => ?_,u,?_,hs,ht⟩
  · by_contra bad
    exact sub ((Sp.raw_unit_iff ..).mp hx) ⟨x,bad,rfl⟩
  · intro y
    rw [Subsingleton.elim y o]
    exact (Sp.raw_unit_iff ..).mpr mem

namespace Centered

variable {A : Trial F σ} (D : Centered A)

def good : Set ((σ → ℂ) × ℂ) := {w | P.subst w D.q ≠ 0}

lemma mem_good (z : (P σ).pt ℂ) :
    P.coordinates σ z ∈ D.good ↔ IsUnit (Sp.raw D.q z.support) := by
  rw [good, Set.mem_ofPred, P.subst_coordinates, ← Sp.eval_raw, z.eval_ne_zero_iff]

lemma admits (x : A.S.pt ratCx) (hx : A.map x ∈ D.good) :
    A.GoodAt x.val.support :=
  D.regular _ (by rw [← Scheme.pt.support_pt, ← D.mem_good]; exact hx)

lemma pencil [Connectivity] : ∃ s nodes, IsPencil F.d A.map D.good s nodes := by
  obtain ⟨d,hd,tube⟩ := tube_of_polynomial D.good V.subst V.continuous_subst D.q D.ne
    (fun _ _ h => by_contra h)
  obtain ⟨s,h⟩ := exists_linked A
    {z | V.subst (V.coordinates σ z) d ≠ 0} d hd
    (by simp [V.subst_coordinates])
  refine ⟨V.coordinates σ s, criterion (π := A.v) A.map.continuous (Trial.absolute A.S)
    (V.coordinates σ) (V.coordinates σ).injective A.t (fun x => A.map_eq x)
    inferInstance A.dim_v A.reg_t tube s h.mem ?_ h.morse h.inj h.links⟩
  intro x hx ex
  let z : A.S.pt ratCx := ⟨x,Subsingleton.elim ..⟩
  exact (A.crit_iff x).mp hx (D.admits z (by rw [A.map_eq]; exact ex)).1.smoothAt

variable [Connectivity] [AnalyticMoves]

def family : TameFamily F where
  S := A.S
  p := A.projection
  σ := σ
  f := A.map
  good := D.good
  s := D.pencil.choose
  nodes := D.pencil.choose_spec.choose
  proper := A.proper_map
  open_good := isOpen_ne_fun (P.continuous_subst _) continuous_const
  path_good := by
    let z := P.coordinates σ (D.zero.pt ratCx)
    have hz : z ∈ D.good := (D.mem_good _).mpr (D.at_zero _)
    exact ⟨_,hz,fun y hy => P.join _ _ y hz hy⟩
  smooth := A.smooth_total
  path_S := A.path_total
  trivial := A.trivial
  move_boundary := A.family.move_boundary
  move_good x hx :=
    A.move x (D.admits x hx) F.W (fun p => ∀ j, ¬ p j) F.memW
  pencil := D.pencil.choose_spec.choose_spec
  algebraic :=
    ⟨⟨_,P.π σ⟩,⟨_,V.π σ⟩,A.f,P.v σ,(P.coordinates σ).toEquiv,(V.coordinates σ).toEquiv,
      inferInstanceAs (IsAffine (P σ)), inferInstanceAs (IsAffine (V σ)),
      A.equation.closed,inferInstanceAs (Smooth A.v),fun _ => rfl,P.coordinates_fst,
      fun x h => (D.admits x h).1.smoothAt⟩

theorem onto [Purity] [AnRegular] (wl : Boundary) :
    Function.Surjective (pullH ℚ (D.family.p.an ratCx) F.r) :=
  trial_surj A wl

end Centered
end AbsoluteHodge.Bridge.Disk.Ambient
