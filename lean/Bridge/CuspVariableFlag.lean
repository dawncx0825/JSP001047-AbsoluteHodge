module
public import Bridge.CuspVariableEnergy
public import Bridge.CuspProfileScale

/-! An exact representative and a filtered comparison form on the
same moving fiber, with a uniform estimate in terms of the radius.
The filtered comparison form is not required to be closed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form Kahler Module
open Disk.Shore Disk.Shore.Compact
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3600000
variable {A : Type} [CommRing A] {F : Fiber A}
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)] [CompactSpace (F.total.pt F.s)]
    (M : F.Mask) (P : LogPole (F.X.pt F.s)) (τ : KForm (F.total.pt F.s))
    {k : ℕ} {p : ℤ} (a : Form (F.X.pt F.s))
local notation "Q" => F.pole_total P
local notation "Z" => F.X.pt F.s
local notation "X" => F.total.pt F.s
local notation "i₀" => (k:ℤ) + 1

def Mask.Prepared (k : ℕ) (p : ℤ) : Prop :=
  ∃ (N : ℕ) (δ : ℝ), 0 < N ∧ 0 < δ ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
    (∀ x, P.r x ≤ u^N → a.ZeroAt x) ∧
    ∃ h : Form Z, h.HasDeg k ∧ (a + d h).IsFil p ∧
      ∀ x, (Q).r x ≤ u^N → BoundedAt τ (F.spread M.θ h) u x

theorem Mask.variable_flag (s : ℕ) (da : a.HasDeg (i₀))
    (H : M.Prepared P τ a k p) :
    ∃ (N : ℕ) (δ K : ℝ), 0 < N ∧ 0 < δ ∧ 0 ≤ K ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
    ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
      [MetrizableSpace Y] (f : C(Y,X)) (hf : HolImmersion f), PureDim Y s →
      M.OffPole P f (u^N) →
      let T := τ.pull f hf
      let w := pullGlobal f (fun y => (hf.holAt y).smoothAt) (F.spread M.θ a)
      d w = 0 →
      ∃ v b : Form Y, v.HasDeg (i₀) ∧ d v = 0 ∧ cls (i₀) v = cls (i₀) w ∧
        b.HasDeg (i₀) ∧ b.IsFil p ∧ hodgeEnergy T s (v-b) ≤
        (finrank ℂ (T.harm 0) : ℂ) * ((K:ℂ) * u) := by
  obtain ⟨N,δ,pN,pδ,H⟩ := H
  obtain ⟨K,pK,q⟩ := M.uniform_error P τ s k
  obtain ⟨L₀⟩ := profile_exists zero_lt_one zero_lt_one
  refine ⟨N+1,min δ L₀.δ,K,Nat.succ_pos _,lt_min pδ L₀.small,pK,?_⟩
  intro u pu hu Y _ _ _ _ _ f hf hd off
  obtain ⟨ha,h,dh,fh,bh⟩ := H u pu (le_min_iff.mp hu).1
  let L := L₀.rescale (pow_pos pu N)
  have op : M.OffPole P f L.δ := by
    intro y hy
    apply (off y hy).trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (le_min_iff.mp hu).2 (pow_pos pu N).le
  let sf : ∀ y, SmoothAt f y := fun y => (hf.holAt y).smoothAt
  let map₀ := pullGlobal f sf
  let v := a + d (P.g L * h)
  let b := P.g L * (a + d h)
  have dv : v.HasDeg (i₀) := da.add (by simpa only [zero_add] using ((P.g_degree L).mul dh).d)
  have db : b.HasDeg (i₀) := by
    simpa only [zero_add,b] using (P.g_degree L).mul (da.add dh.d)
  have fb : b.IsFil p := fh.mul_left _
  dsimp only
  intro ca
  obtain ⟨cv,ev⟩ := M.corrected_class P f sf L h a op ca (i₀)
  refine ⟨map₀ (F.spread M.θ v),map₀ (F.spread M.θ b),
    pull_global_deg sf (F.spread_deg M.dt dv),cv,ev,
    pull_global_deg sf (F.spread_deg M.dt db),pull_global_fil hf.holAt (F.spread_fil fb),?_⟩
  have defeq : v - b = d (P.g L) * h := pole_defect P L h a ha
  rw [← map_sub,F.spread_sub,defeq]
  exact q pu L h dh bh f hf hd

#print axioms Mask.variable_flag
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
