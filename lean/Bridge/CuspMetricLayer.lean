module
public import Bridge.CuspMetricIteration
public import Bridge.CuspMetricSpread
public import Bridge.ReadingDegree

/-! The k-th weight layer on the actual compactified product satisfies
a uniform k-th power bound on all smooth immersed fibres. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form Kahler Module Betti
open Disk.Shore Disk.Shore.Weights Finset
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3800000
variable {A : Type} [CommRing A] (F : Fiber A)
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)] [CompactSpace (F.total.pt F.s)]
    {ι : Type} [LinearOrder ι] [Fintype ι]

theorem uniform_layer_estimate [DrCmp] (M : F.Mask) (P : ι → LogPole (F.X.pt F.s))
    (τ : KForm (F.total.pt F.s)) (n k : ℕ) (γ : Cube ι → Form (F.X.pt F.s))
    (da : ∀ a, (γ a).HasDeg ((n:ℤ) - (a.unop.card:ℤ) - 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R ε : ℝ}, ∀ L : LogProfile R ε, 0 ≤ ε → ε ≤ 1 →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : Y → F.total.pt F.s) (hf : HolImmersion f), PureDim Y n →
      ∃ S : KForm Y, S.betti = (τ.pull f hf).betti ∧
        hodgeEnergy S n (pullGlobal f (fun y => (hf.holAt y).smoothAt)
          (F.spread M.θ (-layer (fun i => (P i).g L) k γ))) ≤
            (finrank ℂ (S.harm 0) : ℂ) * ((K:ℂ) * (ε:ℂ)^k) := by
  let t := (univ : Finset ι).powersetCard k
  let s := t.filter (fun a => a.card ≤ n)
  let l := fun a : Finset ι => a.sort (· ≤ ·)
  let r := fun a : Finset ι => n - a.card
  let Q := fun i => F.pole_total (P i)
  let β := fun a => -F.spread M.θ (faces γ a)
  have db (a) : (β a).HasDeg ((n:ℤ) - (a.card:ℤ)) := (F.spread_deg M.dt (faces_deg da a)).neg
  have dr (a) (ha : a ∈ s) : (β a).HasDeg (r a) := by
    rw [show (r a : ℤ) = (n:ℤ) - (a.card:ℤ) from Int.ofNat_sub (mem_filter.mp ha).2]
    exact db a
  have eq (a) (ha : a ∈ s) : (l a).length + r a = n := by
    rw [show (l a).length = a.card by simp [l]]
    exact Nat.add_sub_of_le (mem_filter.mp ha).2
  have deep (a) (ha : a ∈ s) : k ≤ (l a).length := by
    rw [show (l a).length = a.card by simp [l]]
    exact (mem_powersetCard.mp (mem_filter.mp ha).1).2.ge
  obtain ⟨K,hK,H⟩ := uniform_chain_estimate τ Q s l β r n k dr eq deep
  refine ⟨K,hK,?_⟩
  intro R ε L he hle Y _ _ _ _ _ f hf hd
  obtain ⟨h,dh,bh,e⟩ := F.spread_layer M P L k γ
  have q :
      (∑ a ∈ s, h a * (chainForm (fun i => (Q i).g L) (l a) * β a)) =
      (∑ a ∈ t, h a * (chainForm (fun i => (Q i).g L) (l a) * β a)) := by
    refine Finset.sum_subset (filter_subset _ _) fun a ha hn => ?_
    have le : ¬a.card ≤ n := fun h => hn (mem_filter.mpr ⟨ha,h⟩)
    rw [(db a).eq_zero_of_neg (by omega),mul_zero,mul_zero]
  rw [e]
  have z := H L he hle h (fun a _ => dh a) (fun a _ => bh a) f hf hd
  rw [q] at z
  exact z

#print axioms uniform_layer_estimate
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
