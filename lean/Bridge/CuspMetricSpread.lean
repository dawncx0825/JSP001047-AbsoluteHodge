module
public import Bridge.CuspMetricCoeff
public import Bridge.CuspFiberEnergy
public import Bridge.ReadingTruncation

/-! Express the actual spread as a sum of differentiated ambient
cutoffs times fixed forms. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore Disk.Shore.Weights Finset
set_option maxHeartbeats 2900000
variable {A : Type} [CommRing A] (F : Fiber A)
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)]
    {ι : Type} [LinearOrder ι] [Fintype ι]
    (M : F.Mask) (P : ι → LogPole (F.X.pt F.s)) {R ε : ℝ} (L : LogProfile R ε)
local notation "p₀" => pullGlobal (F.down.an F.s) (smoothAtAn F.s F.down)

theorem coeff_pull (s a : Finset ι) :
    (p₀) (Weights.coeff (fun i => (P i).g L) s a) = Weights.coeff (fun i => (F.pole_total (P i)).g L) s a := by
  induction s using Finset.induction_on_min with
  | empty => simp [Weights.coeff]
  | insert i s l ih =>
    rw [cons_coeff _ l,cons_coeff _ l,map_mul,ih]
    by_cases hi : i ∈ a
    · have h : d ((p₀) ((P i).g L)) = (p₀) (d ((P i).g L)) := d_pull _
      rw [if_pos hi,if_pos hi,← h,cutoff_total]
    rw [if_neg hi,if_neg hi,cutoff_total]

theorem spread_layer (k : ℕ) (γ : Cube ι → Form (F.X.pt F.s)) :
    ∃ h : Finset ι → Form (F.total.pt F.s), (∀ a, (h a).HasDeg 0) ∧
      (∀ a x, ‖(h a).value x‖ ≤ 1) ∧
      F.spread M.θ (-layer (fun i => (P i).g L) k γ) =
        ∑ a ∈ (univ : Finset ι).powersetCard k,
          h a * (chainForm (fun i => (F.pole_total (P i)).g L) (a.sort (· ≤ ·)) * (-F.spread M.θ (faces γ a))) := by
  obtain ⟨h,dh,bh,eh⟩ := coeff_log (fun i => F.pole_total (P i)) L
  refine ⟨h,dh,bh,?_⟩
  rw [layer,spread,map_neg,mul_neg,map_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change -F.spread M.θ (Weights.coeff (fun i => (P i).g L) univ a * faces γ a) = _
  rw [spread_wedge,coeff_pull,eh,mul_assoc,mul_neg,mul_neg]

#print axioms spread_layer
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
