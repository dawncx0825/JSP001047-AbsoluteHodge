module
public import Bridge.CuspLogEstimate
public import Bridge.CuspFiberPole

/-! Move the cutoff to the base of the product. The single mask on
the extra projective factor can be absorbed into a fixed ambient form. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form Kahler Module
open Disk.Shore
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3600000
variable {A : Type} [CommRing A] (F : Fiber A)
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)]
    (M : F.Mask) (P : LogPole (F.X.pt F.s)) {R ε : ℝ} {k : ℕ}
    {α : Form (F.X.pt F.s)}
local notation "p" => pullGlobal (F.down.an F.s) (smoothAtAn F.s F.down)

theorem cutoff_total (L : LogProfile R ε) :
    (p) (P.g L) = (F.pole_total P).g L := by
  unfold LogPole.g logScalar
  erw [pull_ofFun]
  rfl

theorem spread_dg (L : LogProfile R ε) (α : Form (F.X.pt F.s)) :
    F.spread M.θ (d (P.g L) * α) = d ((F.pole_total P).g L) * F.spread M.θ α := by
  have h : d ((p) (P.g L)) = (p) (d (P.g L)) := d_pull _
  rw [spread_wedge,← h,cutoff_total]

theorem fiber_energy [CompactSpace (F.total.pt F.s)]
    (τ : KForm (F.total.pt F.s)) (s : ℕ) (da : α.HasDeg k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R ε : ℝ}, ∀ L : LogProfile R ε, 0 ≤ ε →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : Y → F.total.pt F.s) (hf : HolImmersion f), PureDim Y s →
      let T := τ.pull f hf
      hodgeEnergy T s (pullGlobal f (fun y => (hf.holAt y).smoothAt)
        (F.spread M.θ (d (P.g L) * α))) ≤
        (finrank ℂ (T.harm 0) : ℂ) * ((K:ℂ) * ε) := by
  obtain ⟨K,hK,H⟩ := uniform_log_estimate τ (F.pole_total P) s
    (F.spread_deg M.dt da)
  refine ⟨K,hK,?_⟩
  intro R ε L he Y _ _ _ _ _ f hf hd
  rw [spread_dg]
  exact H L he f hf hd

#print axioms fiber_energy
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
