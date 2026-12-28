module
public import Bridge.OffProfile
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Real Filter

theorem profile_exponential_one {a c : ℝ} (h : a < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      0 < C/y ∧ C/y ≤ 1 ∧ ∃ L : LogProfile (exp (-a*y)) (C/y), L.δ = exp (-c*y) := by
  obtain ⟨C,hC,u⟩ := profile_exponential h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop C,u] with y hy v
  exact ⟨div_pos hC (hC.trans_le hy),(div_le_one (hC.trans_le hy)).mpr hy,v⟩

#print axioms profile_exponential_one
end AbsoluteHodge.Bridge.Disk.Shore
