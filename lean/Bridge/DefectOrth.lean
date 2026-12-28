module
public import Bridge.DefectSign

/-! The Weyl element shifts the Hodge filtration by the codimension of
middle degree. This gives orthogonality for complementary steps. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing VK
open AbsoluteHodge.Polar
open scoped Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (h : X.Proj) {d : ℕ} (hd : X.Dim d)
    (s : R →+* ℂ) [CompactSpace (X.space.pt s)] (g : Kahler (X.scene s))
local notation "C" => X.scene s

omit [CompactSpace (X.space.pt s)] in
theorem cut_anti {n : ℤ} : Antitone (cutF X s n) :=
  fun _ _ he _ hv => (X.MH_good s).f_anti he hv

include h in
theorem type_weyl {n k : ℤ} {x : (X.B s ℂ).slice n}
    (hf : x ∈ cutF X s n k) (hg : x ∈ cutG X s n (n-k)) :
    bettiWeyl X s g hd x.val ∈ (X.MH s).F (d-(n-k)) := by
  let u := (smoothPeriod X s).symm x.val
  have e : (C).per u = x.val := (smoothPeriod X s).apply_symm_apply _
  have hF : u ∈ ((C).dRF k).hIm := by rw [← (X.dRF_tracks s h _).mem,e]; exact hf
  have hG : (C).dRBar.H u ∈ ((C).dRF (n-k)).hIm := by
    rw [← (X.dRF_tracks s h _).mem,Stage.per_dRBar,e]
    exact (X.MH_real s).g _ hg
  have du : (C).dR.H.Deg (k+(n-k)) u :=
    (smoothPeriod_deg X s x.val (DG.mem_slice.mp x.property)).cast (by omega)
  have dim : ∀ y, ((C).cdim y : ℤ) = d := fun y => by rw [hd.cdim]
  let v := harmonicWeyl g dim u
  change (C).per v ∈ (X.MH s).F _
  rw [(X.dRF_tracks s h _).mem,← g.rep_mem_iff, (C).mem_dRF]
  unfold v
  rw [rep_harmonicWeyl]
  exact (type_W g dim (g.rep_both du hF hG)).left.high

include h in
theorem weyl_F (n k : ℤ) :
    ∀ x ∈ cutF X s n k, bettiWeyl X s g hd x.val ∈ (X.MH s).F (d-(n-k)) := by
  have bot (j : ℤ) (hj : n < j) (x) (hx : x ∈ cutF X s n j) :
      bettiWeyl X s g hd x.val ∈ (X.MH s).F (d-(n-j)) := by
    rw [(X.MH_bounds s).f_bot hj (DG.mem_slice.mp x.property) hx,map_zero]
    exact ((X.MH s).hodge.F _).zero_mem
  refine Int.inductionOn' k (n+1) (bot _ (by omega)) ?_ ?_
  · intro j hj _
    exact bot _ (by omega)
  · intro j _ ih x hx
    have m := eq_top_iff.mp (opposed X s n j h).sup_eq_top (Submodule.mem_top (x := x))
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp m
    have hfb : b ∈ cutF X s n (j-1) := by
      rw [eq_sub_of_add_eq' e]
      exact (cutF X s n (j-1)).sub_mem hx (cut_anti X s (by omega) ha)
    have hgb : b ∈ cutG X s n (n-(j-1)) := by rw [show n-(j-1) = n+1-j by omega]; exact hb
    subst x
    change bettiWeyl X s g hd (a.val + b.val) ∈ _
    rw [map_add]
    exact ((X.MH s).hodge.F _).add_mem
      ((X.MH_good s).f_anti (by omega) (ih a ha)) (type_weyl X h hd s g hfb hgb)

theorem weyl_orth {n k l : ℤ} (p : ℤ) {x y : (X.B s ℂ).slice n}
    (hx : x ∈ cutF X s n k) (hy : y ∈ cutF X s n l) (hlt : n < k + l) :
    weylForm X s p g h hd x.val y.val = 0 := by
  let u := (smoothPeriod X s).symm x.val
  let v := (smoothPeriod X s).symm (bettiWeyl X s g hd y.val)
  have eu : (C).per u = x.val := (smoothPeriod X s).apply_symm_apply _
  have ev : (C).per v = bettiWeyl X s g hd y.val := (smoothPeriod X s).apply_symm_apply _
  have hu : u ∈ ((C).dRF k).hIm := by rw [← (X.dRF_tracks s h _).mem,eu]; exact hx
  have hv : v ∈ ((C).dRF (d-(n-l))).hIm := by
    rw [← (X.dRF_tracks s h _).mem,ev]
    exact weyl_F X h hd s g n l y hy
  change (-1:ℂ)^p * X.trace h s ℂ (bCup _ ℂ x.val (bettiWeyl X s g hd y.val)) = 0
  rw [← eu,← ev,← Stage.per_dRCup,Scene.cup_zero hu hv (fun t => by rw [hd.cdim]; omega),
    map_zero,map_zero,mul_zero]

end AbsoluteHodge.Bridge.Disk
