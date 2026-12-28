module
public import Bridge.OpenGlue

/-! Local extension preserving zero restrictions on transverse
submanifolds. The factorization through an intersection is used only
on an open neighborhood of the point of evaluation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open OAI.NumberTheory.Transcendence Analytic Form
open TopologicalSpace (Opens)
open Set Filter Topology
set_option maxHeartbeats 2400000
variable {X D Y Z : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
    {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {U : Opens X} {r : X → D} {β : Form D} {α θ : Form X} {q p : ℤ}

def extend (hr : HolOn r U) (β : Form D) : Form X U :=
  pull r hr.smoothOn (V := ⊤) (show MapsTo r U (⊤ : Opens D) from fun _ _ => trivial) β

def Local (U : Opens X) (r : X → D) (hr : HolOn r U)
    (θ α : Form X) (β : Form D) : Prop :=
  (∀ x, α.EqAt (restr (show U ≤ ⊤ from le_top) θ * extend hr β) x) ∧
  (∀ x ∉ U, α.ZeroAt x ∧ θ.ZeroAt x)

theorem local_form (hr : HolOn r U) (db : β.HasDeg q) (fb : β.IsFil p)
    {k : Set X} (hc : IsClosed k) (hsub : k ⊆ U) (hs : θ.SupportedIn k) (ht : θ.HasDeg 0) :
    ∃ α : Form X, α.HasDeg q ∧ α.IsFil p ∧ Local U r hr θ α β := by
  have de : (extend hr β).HasDeg q := db.pull hr.smoothOn _
  have fe : (extend hr β).IsFil p := fb.pull hr _
  obtain ⟨a,da,sa,ea⟩ := localize hc hsub hs ht de
  exact ⟨a,da,local_fil ea (fe.mul_left _),ea,fun x h =>
    ⟨sa x (fun k => h (hsub k)),hs x (fun k => h (hsub k))⟩⟩

theorem Local.on_main {hr : HolOn r U} (A : Local U r hr θ α β)
    (hf : ∀ x, SmoothAt f x) (left : ∀ v, f v ∈ U → r (f v) = v) :
    pullGlobal f hf α = pullGlobal f hf θ * β := by
  apply ext_of_eqAt
  intro z _
  by_cases h : f z ∈ U
  · intro n w t e hw
    have u : SmoothAt (f ∘ w) t := (hf _).comp hw
    have m : (f ∘ w) t ∈ U := by simpa only [Function.comp_apply,e] using h
    have test : Tests U (f ∘ w) t := ⟨u,m⟩
    have v := A.1 (f (w t))
    have l : r ∘ (f ∘ w) =ᶠ[𝓝 t] w := by
      filter_upwards [u.continuousAt.eventually (U.isOpen.eventually_mem m)]
        with a ha using left _ ha
    erw [eval_pullGlobal hw,v (q := f ∘ w) (s := t) rfl u,eval_mul,eval_restr test,
      extend,eval_pull test,β.eval_congr l,eval_mul,eval_pullGlobal hw]
  · have zero (a : Form X) (e : a.ZeroAt (f z)) : (pullGlobal f hf a).ZeroAt z := by
      rw [ZeroAt,← map_zero (pullGlobal f hf)]
      exact e.pull trivial trivial EventuallyEq.rfl
    obtain ⟨za,zt⟩ := A.2 _ h
    exact (zero α za).trans (by simpa only [zero_mul] using
      ((zero θ zt).mul (EqAt.refl β z)).symm)

theorem Local.on_other {hr : HolOn r U} (A : Local U r hr θ α β)
    {g : C(Y,X)} (hg : ∀ y, SmoothAt g y) {e : C(Z,D)} (he : HolEmbedding e)
    (hz : pullGlobal e (fun w => (he.holAt w).smoothAt) β = 0)
    (hit : ∀ y, g y ∈ U → r (g y) ∈ range e) :
    pullGlobal g hg α = 0 := by
  apply ext_of_eqAt
  intro z _
  by_cases h : g z ∈ U
  · have : Nonempty Z := ⟨(hit z h).choose⟩
    intro n w t v hw
    have u : SmoothAt (g ∘ w) t := (hg _).comp hw
    have m : (g ∘ w) t ∈ U := by simpa only [Function.comp_apply,v] using h
    have test : Tests U (g ∘ w) t := ⟨u,m⟩
    let l := Function.invFun e ∘ r ∘ g ∘ w
    have eq : e ∘ l =ᶠ[𝓝 t] r ∘ g ∘ w := by
      filter_upwards [u.continuousAt.eventually (U.isOpen.eventually_mem m)]
        with a ha using Function.invFun_eq (hit _ ha)
    have sm : SmoothAt l t := he.regAt_comp_iff.mp (((hr m).smoothAt.comp u).congr eq.symm)
    have b := congrArg (fun a : Form Z => a.eval l t) hz
    rw [eval_pullGlobal sm,eval_zero,β.eval_congr eq] at b
    erw [eval_pullGlobal hw,A.1 (g (w t)) (q := g ∘ w) (s := t) rfl u,eval_mul,
      extend,eval_restr test,eval_pull test,b,mul_zero,eval_zero]
  · rw [← map_zero (pullGlobal g hg)]
    exact (A.2 _ h).1.pull trivial trivial EventuallyEq.rfl

#print axioms Local.on_other
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
