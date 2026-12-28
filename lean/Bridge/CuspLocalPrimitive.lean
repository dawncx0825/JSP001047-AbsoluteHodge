module

public import Bridge.CuspRetraction
public import Bridge.CuspFixedHomotopy
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFil

/-! Local primitive of a smooth relative cycle.  Only the primitive on
the boundary must be filtered. The local ambient primitive has a filtered
approximation whose values on the boundary agree in all directions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Retraction
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 2100000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {U : Opens X} (R : Retraction f U) {α : Form X} {β : Form D} {i p : ℤ}

theorem mapsTop : MapsTo R.r U (⊤ : Opens D) := fun _ _ => trivial

def extension (β : Form D) : Form X U :=
  pull R.r R.hol.smoothOn (V := ⊤) R.mapsTop β

def primitive (α : Form X) (β : Form D) : Form X U :=
  R.extension β + R.hom.K α

theorem extension_deg (hb : β.HasDeg (i-1)) : (R.extension β).HasDeg (i-1) :=
  hb.pull R.hol.smoothOn _

theorem extension_fil (hb : β.IsFil p) : (R.extension β).IsFil p :=
  hb.pull R.hol _

theorem primitive_deg (ha : α.HasDeg i) (hb : β.HasDeg (i-1)) :
    (R.primitive α β).HasDeg (i-1) :=
  (R.extension_deg hb).add (R.hom.hasDeg_K ha)

theorem primitive_d (ha : d α = 0) (hb : pullGlobal f hf α = d β) :
    d (R.primitive α β) = restr (show U ≤ ⊤ from le_top) α := by
  have hend : R.hom.atTime right_mem_uIcc α = restr (show U ≤ ⊤ from le_top) α :=
    pull_congr R.finish α
  have hstart : R.hom.atTime left_mem_uIcc α = d (R.extension β) := by
    erw [extension,d_pull,← hb]
    unfold pullGlobal
    erw [← pull_comp]
    exact pull_congr R.start α
  have h := R.hom.K_d α
  rw [ha,map_zero,zero_add,hend,hstart] at h
  rw [primitive,map_add,h,add_comm,sub_add_cancel]

theorem primitive_value [CManifold X] (α : Form X) (β : Form D) {z : D} (hz : f z ∈ U) :
    (R.primitive α β).EqAt (R.extension β) (f z) := by
  have h := fixed_K R.hom α hz (R.fix z hz)
  simpa only [primitive,add_zero] using (EqAt.refl (R.extension β) (f z)).add h

theorem extension_pull {z : D} (hz : f z ∈ U) (hf : ∀ x, SmoothAt f x)
    {φ : Form X} (hφ : φ.EqAt (R.extension β) (f z)) :
    (pullGlobal f hf φ).EqAt β z := by
  intro n q a eq sm
  have hq : SmoothAt (f ∘ q) a := (hf _).comp sm
  have hU : (f ∘ q) a ∈ U := by simpa only [Function.comp_apply,eq] using hz
  have e : R.r ∘ (f ∘ q) =ᶠ[𝓝 a] q := by
    filter_upwards [hq.continuousAt.eventually (U.isOpen.eventually_mem hU)]
      with t ht using R.left _ ht
  have v : φ.EqAt (R.extension β) ((f ∘ q) a) := by
    simpa only [Function.comp_apply,eq] using hφ
  erw [eval_pullGlobal sm,v.eval,extension,eval_pull (show Tests U (f ∘ q) a from ⟨hq,hU⟩)]
  exact β.eval_congr e

theorem primitive_zero {z : D} (hz : f z ∈ U)
    (ha : ∀ᶠ y in 𝓝 (f z), α.ZeroAt y) (hb : ∀ᶠ a in 𝓝 z, β.ZeroAt a) :
    ∀ᶠ y in 𝓝 (f z), (R.primitive α β).ZeroAt y := by
  have h : ∀ᶠ y in 𝓝 (f z), β.ZeroAt (R.r y) :=
    (R.hol hz).continuousAt.eventually (by rw [R.left z hz]; exact hb)
  filter_upwards [h,zero_K_germ R.hom hz (R.fix z hz) ha,
    U.isOpen.eventually_mem hz] with y hy hg hu
  have v : (R.extension β).ZeroAt y := by
    intro n q a eq sm
    have vt : Tests U q a := ⟨sm,eq.symm ▸ hu⟩
    erw [extension,eval_pull vt,eval_zero]
    have e : β.ZeroAt ((R.r ∘ q) a) := by simpa only [Function.comp_apply,eq] using hy
    exact e.eval_eq_zero
  simpa only [primitive,zero_add] using v.add hg

#print axioms primitive_d
#print axioms primitive_value
#print axioms primitive_zero
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Retraction
