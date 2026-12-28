module
public import Bridge.K1RootSmooth
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-! Torsors over the punctured chart. Only the base change to the
countable chart ring needs a torsor law over extension fields. Inertia
commutes with the action on the fiber, so every exponent of the group
annihilates inertia. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MarkedSystems.Puiseux

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) (f : B →+* D.L) {G : Type} [Group G] (T : Torsor B G)

private lemma chart_countable : Countable D.L := by
  obtain ⟨ι, _, _, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType ℚ D.L)
  have : Countable (MvPolynomial ι ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  exact surj.countable

private lemma push_on_chart {K : Type} [Field K] (x : D.L →+* K)
    (y z : Sol (x.comp f) T) : ∃ g, T.pushSol g y = z := by
  let := f.toAlgebra
  let := chart_countable D
  let Y := (D.pullSol f T x).symm y
  let Z := (D.pullSol f T x).symm z
  obtain ⟨g,hg,_⟩ := (T.baseChange D.L).unique_pushSol x Y Z
  have move : (D.pullSol f T x) ((T.baseChange D.L).pushSol g Y) =
      T.pushSol g ((D.pullSol f T x) Y) := T.tensorEquiv_baseAct D.L _ _
  rw [hg] at move
  change D.pullSol f T x ((D.pullSol f T x).symm z) =
    T.pushSol g (D.pullSol f T x ((D.pullSol f T x).symm y)) at move
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at move
  exact ⟨g,move.symm⟩

lemma mild_torsor (e : ℕ+) (kill : ∀ g : G, g ^ (e : ℕ) = 1) :
    D.Mild f T e := by
  intro p hp
  obtain ⟨x,hx⟩ := Tab.generic p hp
  refine ⟨x,hx,(D.mildAt_iff ..).mpr ?_⟩
  let base := (D.mer x 1).comp f
  let σ := spin base T wheel
  apply Equiv.ext
  intro y
  obtain ⟨g,hg⟩ := push_on_chart D f T ((Series.send 1).comp (D.mer x 1)) y (σ y)
  have pow (m : ℕ) : (σ ^ m) y = T.pushSol (g ^ m) y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply,ih,pow_succ,T.pushSol_mul,hg]
      exact Sol.ext fun _ => rfl
  change (σ ^ (e : ℕ)) y = y
  rw [pow,kill,T.pushSol_one]

lemma cap_torsor_sol (x : D.R →+* ℂ) : Nonempty (Sol x (D.Cap f T)) := by
  have ker : RingHom.ker (algebraMap D.R (D.Cap f T)) ≤ RingHom.ker x := by
    intro a ha
    have ha' : algebraMap D.L (D.Pull f T) (algebraMap D.R D.L a) = 0 :=
      congrArg Subtype.val (show algebraMap D.R (D.Cap f T) a = 0 from ha)
    have zero : algebraMap D.R D.L a = 0 := by
      have : IsReduced D.L := isReduced_of_smooth ℚ D.L
      apply IsNilpotent.eq_zero
      change algebraMap D.R D.L a ∈ (⊥ : Ideal D.L).radical
      rw [← Ideal.sInf_minimalPrimes]
      refine Ideal.mem_sInf.mpr fun p hp => ?_
      obtain ⟨v,hv⟩ := Tab.generic p hp
      obtain ⟨u⟩ := T.nonempty (v.comp f)
      let y := (D.pullSol f T v).symm u
      rw [← hv,RingHom.mem_ker,← y.commutes,ha',map_zero]
    have h := D.injective (zero.trans (map_zero _).symm)
    exact RingHom.mem_ker.mpr (h ▸ map_zero _)
  have hi : (algebraMap D.R (D.Cap f T)).IsIntegral := by exact Algebra.IsIntegral.isIntegral
  obtain ⟨y,rfl⟩ := lift_algClosed_of_integral hi x ker
  exact ⟨y,fun _ => rfl⟩

theorem root_law : RootLaw where
  regular D := D.regular
  generic := Tab.generic
  exists_mild D _ _ f F := D.exists_mild f F
  root D _ _ f F _ _ _ _ e := (D.root_iff f F e).2
  heal D _ _ f F := D.heal f F
  mild_every D _ _ f F := mild_every D f F
  mild_torsor D _ _ f _ _ _ T := mild_torsor D f T
  cap_torsor_sol D _ _ f _ _ _ T := cap_torsor_sol D f T
  mild_smooth D _ _ f F := mild_smooth D f F

end AbsoluteHodge.Bridge.K1
