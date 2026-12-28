module
public import Bridge.OrbitRealBlend
public import Bridge.OrbitRealSlice

/-! Rational arcs in the coefficient space. The same arc works after
every positive power substitution, and the jet and auxiliary value are
prescribed independently of the finite list of loops. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Curves

namespace Arc

abbrev Space (ι : Type) := (ι → ℂ) × ℂ
variable {ι : Type} [Fintype ι] (A B D : Space ι) (b : Bubble ι) (k : ℕ)

def curve (t : ℂ) : Space ι := blend A B D (t,b.val (zoom k t))

def regular (b : Bubble ι) (k : ℕ) (t : ℂ) := Polynomial.aeval (zoom k t) b.Q ≠ 0

def good (U : Set (Space ι)) (n : ℕ) : Set ℂ :=
  {w | regular b k (w ^ n) ∧ curve A B D b k (w ^ n) ∈ U}

theorem cont {t : ℂ} (h : regular b k t) : ContinuousAt (curve A B D b k) t :=
  (blend A B D).continuous.continuousAt.comp (continuousAt_id.prodMk_nhds
    ((b.continuousAt_val _ h).comp (show Continuous (zoom k) by unfold zoom; fun_prop).continuousAt))

theorem good_open {U : Set (Space ι)} (ho : IsOpen U) (n : ℕ) :
    IsOpen (good A B D b k U n) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hp := (show Continuous (fun w : ℂ => w^n) by fun_prop).continuousAt (x := w)
  have hq := ((b.Q.continuous_aeval.comp (show Continuous (zoom k) by unfold zoom; fun_prop)).continuousAt.comp hp).eventually_ne hw.1
  filter_upwards [hq,(cont A B D b k hw.1).comp (f := fun w : ℂ => w^n) hp (ho.mem_nhds hw.2)] with y hy he using ⟨hy,he⟩

def path (U : Set (Space ι)) (n : ℕ) : C(good A B D b k U n,U) where
  toFun w := ⟨_,w.property.2⟩
  continuous_toFun := (continuous_iff_continuousAt.mpr fun w =>
    (cont A B D b k w.property.1).comp (continuous_subtype_val.pow n).continuousAt).subtype_mk _

variable {U : Set (Space ι)} {x : U} {m : ℕ}

def Prescribed (γ : Fin m → πpath x x) : Prop :=
  0 < k ∧ regular b k 0 ∧ regular b k 1 ∧
  curve A B D b k 0 = A ∧ HasDerivAt (curve A B D b k) B 0 ∧ curve A B D b k 1 = D ∧
    ∀ n : ℕ, n ≠ 0 → Captures (path A B D b k U n) γ

theorem exists_prescribed (ho : IsOpen U) (γ : Fin m → πpath x x) :
    ∃ b : Bubble ι, ∀ᶠ k : ℕ in atTop, Prescribed A B D b k γ := by
  obtain ⟨b,_,_,_,cap⟩ := BubbleTheorem.assemblyStep ho γ (fun _ => 0) 0
  have hn : b.Q ≠ 0 := by
    obtain ⟨u,_⟩ := cap
    exact fun h => u.property.1 (by simp [h])
  obtain ⟨K,hK,hc⟩ := cap.compact
  let := isCompact_iff_compactSpace.mp hK
  let z : C(K,ℂ) := ⟨fun a => a.val.val,by fun_prop⟩
  refine ⟨b,?_⟩
  filter_upwards [capture_patch ho hc z (blend A B D) (blend_two A B D),
    away_roots b.Q hn (a := 0) (by norm_num),away_roots b.Q hn (a := 1) (by norm_num),
    eventually_gt_atTop 0] with k hk hz ho hk'
  refine ⟨hk',hz,ho,blend_zero ..,blend_deriv A B D ?_,blend_one ..,?_⟩
  · exact (b.continuousAt_val _ hz).comp
      (show Continuous (zoom k) by unfold zoom; fun_prop).continuousAt
  intro n h
  obtain ⟨w,f,hw,hf,cap'⟩ := hk n h
  have he (a : K) : curve A B D b k (w a ^ n) = (f a).val := by
    rw [curve,hw,hf]
    rfl
  have hg (a : K) : w a ∈ good A B D b k U n := by
    refine ⟨?_,by rw [he];exact (f a).property⟩
    unfold regular
    rw [hw]
    exact a.val.property.1
  exact cap'.of_factor _ ⟨_,w.continuous.subtype_mk hg⟩ (fun a => Subtype.ext (he a))

end Arc
end AbsoluteHodge.Bridge.Disk
