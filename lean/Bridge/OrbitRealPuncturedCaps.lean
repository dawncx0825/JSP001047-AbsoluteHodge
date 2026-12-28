module
public import Bridge.OrbitRealThreeCaps
public import Mathlib.Analysis.Complex.Basic

/-! Cover an entire punctured disk by three open convex sets with
nonempty pairwise intersections and empty triple intersection. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Nearby
open Set Metric

structure Cap (r : ℝ) (U : Set ℂ) : Prop where
  op : IsOpen U
  convex : Convex ℝ U
  small : U ⊆ ball 0 r
  punctured : (0:ℂ) ∉ U

variable {r : ℝ} {U V : Set ℂ}

theorem Cap.inter (h : Cap r U) (g : Cap r V) : Cap r (U ∩ V) :=
  ⟨h.op.inter g.op,h.convex.inter g.convex,inter_subset_left.trans h.small,
    fun e => h.punctured e.1⟩

theorem caps (hr : 0 < r) :
    ∃ A B C : Set ℂ, Cap r A ∧ Cap r B ∧ Cap r C ∧
      ball 0 r \ {0} = A ∪ B ∪ C ∧ (∀ x ∈ A, x ∈ B → x ∉ C) ∧
      (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty := by
  let A := ball (0:ℂ) r ∩ {z | 0 < z.re}
  let B := ball (0:ℂ) r ∩ {z | 0 < z.im}
  let C := ball (0:ℂ) r ∩ {z | z.re + z.im < 0}
  have a : Cap r A :=
    ⟨isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re),
      (convex_ball ..).inter (convex_halfSpace_gt Complex.reCLM.isLinear _),
      inter_subset_left,fun e => lt_irrefl (0:ℝ) e.2⟩
  have b : Cap r B :=
    ⟨isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im),
      (convex_ball ..).inter (convex_halfSpace_gt Complex.imCLM.isLinear _),
      inter_subset_left,fun e => lt_irrefl (0:ℝ) e.2⟩
  have c : Cap r C :=
    ⟨isOpen_ball.inter (isOpen_lt (Complex.continuous_re.add Complex.continuous_im)
      continuous_const),
      (convex_ball ..).inter (convex_halfSpace_lt (Complex.reCLM+Complex.imCLM).isLinear _),
      inter_subset_left,fun e => by simp [C] at e⟩
  refine ⟨A,B,C,a,b,c,?_,?_,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨hz,hne⟩
      by_cases x : 0 < z.re
      · exact .inl (.inl ⟨hz,x⟩)
      by_cases y : 0 < z.im
      · exact .inl (.inr ⟨hz,y⟩)
      refine .inr ⟨hz,?_⟩
      change z.re + z.im < 0
      by_contra e
      exact hne (show z = 0 from Complex.ext (by simp;linarith) (by simp;linarith))
    · rintro ((h|h)|h)
      · exact ⟨h.1,fun (e : z = 0) => a.punctured (e ▸ h)⟩
      · exact ⟨h.1,fun (e : z = 0) => b.punctured (e ▸ h)⟩
      · exact ⟨h.1,fun (e : z = 0) => c.punctured (e ▸ h)⟩
  · rintro x ⟨_,a : 0 < x.re⟩ ⟨_,b : 0 < x.im⟩ ⟨_,c : x.re + x.im < 0⟩
    linarith
  · let z : ℂ := ⟨r/4,r/4⟩
    have hz : z ∈ ball 0 r := by
      rw [mem_ball,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
        dsimp [z];rw [abs_of_pos (by positivity : 0 < r/4)];linarith)
    exact ⟨z,⟨hz,by change 0 < r/4;positivity⟩,hz,by change 0 < r/4;positivity⟩
  · let z : ℂ := ⟨r/4,-(r/2)⟩
    have hz : z ∈ ball 0 r := by
      rw [mem_ball,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
        dsimp [z];rw [abs_neg,abs_of_pos (by positivity : 0 < r/4),
          abs_of_pos (by positivity : 0 < r/2)];linarith)
    exact ⟨z,⟨hz,by change 0 < r/4;positivity⟩,hz,by change r/4+ -(r/2)<0;linarith⟩
  · let z : ℂ := ⟨-(r/2),r/4⟩
    have hz : z ∈ ball 0 r := by
      rw [mem_ball,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
        dsimp [z];rw [abs_neg,abs_of_pos (by positivity : 0 < r/4),
          abs_of_pos (by positivity : 0 < r/2)];linarith)
    exact ⟨z,⟨hz,by change 0 < r/4;positivity⟩,hz,by change -(r/2)+r/4<0;linarith⟩

end AbsoluteHodge.Bridge.Disk.Nearby
