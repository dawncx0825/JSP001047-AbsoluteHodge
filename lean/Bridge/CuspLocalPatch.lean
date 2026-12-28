module

public import Bridge.CuspLocalPrimitive
public import Bridge.CuspCompactSupport

/-! A single step in the finite-chart construction of the relative
primitive. Vanishing already achieved near an earlier point is preserved. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 2600000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {U : Opens X} {α γ φ θ : Form X} {β : Form D} {i p : ℤ}

theorem local_deg {a : Form X U} (e : ∀ x, γ.EqAt a x)
    (ha : a.HasDeg i) : γ.HasDeg i := by
  refine hasDeg_of_eval fun n q t _ => ?_
  rw [(e (q t)).eval]
  exact ha.eval q t

theorem local_fil {a : Form X U} (e : ∀ x, φ.EqAt a x)
    (ha : a.IsFil p) : φ.IsFil p := by
  apply isFil_of_local
  intro x _
  by_cases h : x ∈ U
  · exact ⟨_,a,h,e x,ha⟩
  · exact ⟨⊤,0,trivial,((e x).trans (zeroAt_of_notMem h)).trans eqAt_zero,isFil_zero _⟩

theorem localize {k : Set X} (hc : IsClosed k) (hsub : k ⊆ U)
    (hs : θ.SupportedIn k) (ht : θ.HasDeg 0) {a : Form X U} (ha : a.HasDeg i) :
    ∃ v : Form X, v.HasDeg i ∧ v.SupportedIn k ∧
      ∀ x, v.EqAt (restr (show U ≤ ⊤ from le_top) θ * a) x := by
  have h : (restr (show U ≤ ⊤ from le_top) θ).SupportedIn k := by
    intro x hx
    by_cases hu : x ∈ U
    · exact ((restr_eqAt _ θ hu).trans (hs x hx)).trans eqAt_zero
    · exact zeroAt_of_notMem hu
  obtain ⟨v,hv,e⟩ := (h.mul_right a).exists_extend hc hsub
  exact ⟨v,local_deg e (by simpa only [zero_add] using (ht.restr (show U ≤ ⊤ from le_top)).mul ha),
    hv,e⟩

def GermZero (f : C(D,X)) (α : Form X) (β : Form D) (z : D) : Prop :=
  (∀ᶠ y in 𝓝 (f z), α.ZeroAt y) ∧ (∀ᶠ y in 𝓝 z, β.ZeroAt y)

theorem Retraction.patch [CManifold X] (R : Retraction f U)
    (ha : α.HasDeg i) (hb : β.HasDeg (i-1)) (fb : β.IsFil p)
    (ca : d α = 0) (cb : pullGlobal f hf α = d β)
    {k : Set X} (hc : IsClosed k) (hsub : k ⊆ U)
    (hs : θ.SupportedIn k) (ht : θ.HasDeg 0) :
    ∃ γ φ : Form X, γ.HasDeg (i-1) ∧ φ.HasDeg (i-1) ∧ φ.IsFil p ∧
      (∀ z, γ.EqAt φ (f z)) ∧
      pullGlobal f hf γ = pullGlobal f hf θ * β ∧
      (∀ x ∈ U, (∀ᶠ y in 𝓝 x, θ.EqAt (1 : Form X) y) → (d γ).EqAt α x) ∧
      (∀ z, GermZero f α β z → ∀ᶠ y in 𝓝 (f z), γ.ZeroAt y) := by
  obtain ⟨a,da,sa,ea⟩ := localize hc hsub hs ht (R.primitive_deg ha hb)
  obtain ⟨b,db,sb,eb⟩ := localize hc hsub hs ht (R.extension_deg hb)
  have eq (z : D) : a.EqAt b (f z) := by
    by_cases h : f z ∈ U
    · exact (ea _).trans (((EqAt.refl _ _).mul (R.primitive_value α β h)).trans (eb _).symm)
    · have hn : f z ∉ k := fun q => h (hsub q)
      exact (sa _ hn).trans (sb _ hn).symm
  refine ⟨a,b,da,db,local_fil eb ((R.extension_fil fb).mul_left _),eq,?_,?_,?_⟩
  · apply ext_of_eqAt
    intro z _
    by_cases h : f z ∈ U
    · intro n q t e hq
      have u : SmoothAt (f ∘ q) t := (hf _).comp hq
      have m : (f ∘ q) t ∈ U := by simpa only [Function.comp_apply,e] using h
      have test : Tests U (f ∘ q) t := ⟨u,m⟩
      have v := (eq (q t)).trans (eb (f (q t)))
      have r : R.r ∘ (f ∘ q) =ᶠ[𝓝 t] q := by
        filter_upwards [u.continuousAt.eventually (U.isOpen.eventually_mem m)]
          with w hw using R.left _ hw
      change a.EqAt _ ((f ∘ q) t) at v
      rw [eval_pullGlobal hq,v.eval,eval_mul,eval_restr test,
        Retraction.extension,eval_pull test,β.eval_congr r,eval_mul,eval_pullGlobal hq]
    · have hn : f z ∉ k := fun q => h (hsub q)
      have za : (pullGlobal f hf a).ZeroAt z := by
        intro n q t e hq
        rw [eval_pullGlobal hq,eval_zero]
        exact (show a.ZeroAt ((f ∘ q) t) by simpa only [Function.comp_apply,e] using sa _ hn).eval_eq_zero
      have zt : (pullGlobal f hf θ).ZeroAt z := by
        intro n q t e hq
        rw [eval_pullGlobal hq,eval_zero]
        exact (show θ.ZeroAt ((f ∘ q) t) by simpa only [Function.comp_apply,e] using hs _ hn).eval_eq_zero
      exact za.trans (by simpa only [zero_mul] using (zt.mul (EqAt.refl β z)).symm)
  · intro x hx one
    have ev : ∀ᶠ y in 𝓝 x, a.EqAt (R.primitive α β) y := by
      filter_upwards [U.isOpen.eventually_mem hx,one] with y hy h
      have et := (restr_eqAt (show U ≤ ⊤ from le_top) θ hy).trans h
      have et' : (restr (show U ≤ ⊤ from le_top) θ).EqAt (1 : Form X U) y :=
        et.trans (eqAt_one trivial hy)
      exact (ea y).trans (by simpa only [one_mul] using (et'.mul (EqAt.refl (R.primitive α β) y)))
    have e := eqAt_d ev trivial hx
    rw [R.primitive_d ca cb] at e
    exact e.trans (restr_eqAt _ α hx)
  · intro z hz
    by_cases h : f z ∈ U
    · filter_upwards [R.primitive_zero h hz.1 hz.2] with y hy
      exact ((ea y).trans (by simpa only [mul_zero] using (EqAt.refl _ y).mul hy)).trans eqAt_zero
    · exact (hc.isOpen_compl.eventually_mem (show f z ∈ kᶜ from fun q => h (hsub q))).mono sa

#print axioms Retraction.patch
end AbsoluteHodge.Bridge.Disk.Shore.Compact
