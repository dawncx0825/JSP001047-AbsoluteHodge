module
public import Bridge.DefectLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents

/-! A continuous path in a marked base which factors through a line cover
suffices to test flatness of the Hodge projections on that path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic TensorProduct
open Polynomial

variable {R : Type} [CommRing R] {X : QP R} (hX : X.Proj)
    {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {n : ℤ} {f : A → R →+* ℂ} (hf : Continuous f)

def testPath {x y : A} (γ : PathQ x y) : Prop :=
  ∀ v : (X.B (f x) ℂ).slice n, geomFixed hX hf x v → commutesAt hX hf γ v

theorem testPath.comp {g : B → A} (hg : Continuous g)
    (h : fixedPart hX (n := n) (hf.comp hg)) {x y : B} (γ : PathQ x y) :
    testPath hX (n := n) hf (γ.push hg) :=
  fun v hv => commutesAt_push hX hf hg γ v (h _ _ γ v (geomFixed_push hX hf hg hv))

theorem testPath.factor {g : B → A} (hg : Continuous g) {d : D → B} (hd : Continuous d)
    (h : fixedPart hX (n := n) (hf.comp hg)) {a : D → A} (ha : Continuous a)
    (e : a = g ∘ d) {x y : D} (γ : PathQ x y) :
    testPath hX (n := n) hf (γ.push ha) := by
  subst a
  rw [PathQ.push_comp _ hd hg]
  exact testPath.comp hX hf hg h _

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj)
    (F : Pass Z W) {S : Type} [CommRing S]

def curveTrace (a : D → Z.Mark) (ha : Continuous a) : Z.A →+* C(D,ℂ) :=
  Sch.curveHom (markEval Z ∘ a)
    (continuous_ringHom_iff.mp ((markEval Z).continuous.comp ha))

theorem testPath.line {P : ℂ[X]} (hp : P ≠ 0)
    (u : Localization.Away P →+* S) (hu : u.IsEtCover)
    (b : Z.A →+* S)
    (hb : b.comp (algebraMap Z.E Z.A) = (u.comp (openLine P)).comp (algebraMap Z.E ℂ))
    (a : D → Z.Mark) (ha : Continuous a)
    (k : S →+* C(D,ℂ)) (hk : ∀ t z, k (u (openLine P z)) t = z)
    (h : ∀ r, k (b r) = curveTrace a ha r)
    {x y : D} (γ : PathQ x y) (n : ℤ) :
    testPath hY (n := n) (passEval F).continuous ((γ.push ha).push Z.loc.continuous) := by
  let U := (Sch.spec (u.comp (openLine P))).pt (.id ℂ)
  let g : U → Z.Pt := fun v => ⟨v.1.comp b,fun c =>
    (congrArg v.1 (RingHom.congr_fun hb c)).trans (RingHom.congr_fun v.2 _)⟩
  have hg : Continuous g := (Sol.continuous_iff _).mpr fun r => Sch.continuous_spec (b r)
  let d : D → U := fun t => ⟨(Sch.plotEv ℂ t).comp k,RingHom.ext (hk t)⟩
  have hd : Continuous d := Sch.continuous_spec_iff.mpr fun r => (k r).continuous
  rw [← PathQ.push_comp]
  refine testPath.factor hY (passEval F).continuous hg hd ?_ _ ?_ γ
  · exact fixedPart_line hY hp u hu (b.comp F.ψ) n
  · exact funext fun t => Sol.ext fun r => congrArg (fun w : C(D,ℂ) => w t) (h r).symm

end AbsoluteHodge.Bridge.Disk
