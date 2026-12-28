module
public import Bridge.OrbitRealReachTuning
public import Bridge.K1Root
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LineChart
public import OAI.NumberTheory.Transcendence.Curves.Cover.Tame

/-! A finite étale cover over a simply connected parameter domain is identified with every fiber by its continuous solution sections. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {M : Type} [TopologicalSpace M] (f : M → A →+* ℂ)

structure Sheets (f : M → A →+* ℂ) (B : Type) [CommRing B] [Algebra A B] where
  val (x : M) : Sol (f x) B
  cont (b : B) : Continuous fun x => val x b

def spot {R : Type} [CommRing R] (g : R →+* ℂ) : Sol (algebraMap ℤ ℂ) R :=
  ⟨g,DFunLike.congr_fun (Subsingleton.elim (g.comp (algebraMap ℤ R)) _)⟩

variable [Algebra.Etale A B] [Module.Finite A B]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]

theorem sheets_bij (cf : ∀ a, Continuous fun x => f x a) (x : M) :
    Function.Bijective (fun v : Sheets f B => v.val x) := by
  let π := Sol.isCoveringMap_restrict A (ι := algebraMap ℤ ℂ) (B := B)
  constructor
  · intro u v h
    let g (w : Sheets f B) (x : M) := spot (w.val x).toRingHom
    have c (w : Sheets f B) : Continuous (g w) := (Sol.continuous_iff _).mpr w.cont
    have e (w : Sheets f B) : (Sol.restrict A) ∘ g w = fun x => spot (f x) :=
      funext fun x => Sol.ext (w.val x).commutes
    have eq := π.eq_of_comp_eq (c u) (c v) ((e u).trans (e v).symm) x
      (congrArg (fun a : Sol (f x) B => spot a.toRingHom) h)
    have p : u.val = v.val :=
      funext fun t => Sol.ext fun b => DFunLike.congr_fun (congrFun eq t) b
    cases u;cases v
    cases p
    rfl
  · intro y
    let F : C(M,Sol (algebraMap ℤ ℂ) A) :=
      ⟨fun t => spot (f t),(Sol.continuous_iff _).mpr cf⟩
    obtain ⟨g,⟨gx,pg⟩,-⟩ := π.existsUnique_continuousMap_lifts F x (spot y.toRingHom)
      (Sol.ext y.commutes)
    refine ⟨⟨fun t => ⟨(g t).toRingHom,fun a => DFunLike.congr_fun (congrFun pg t) a⟩,
      fun b => (Sol.continuous_apply b).comp g.continuous⟩,?_⟩
    exact Sol.ext fun b => DFunLike.congr_fun gx b

def value (cf : ∀ a, Continuous fun x => f x a) (x : M) :
    Sheets f B ≃ Sol (f x) B :=
  Equiv.ofBijective _ (sheets_bij f cf x)

end AbsoluteHodge.Bridge.Disk.Shore
