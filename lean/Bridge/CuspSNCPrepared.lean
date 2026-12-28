module
public import Bridge.CuspSNCGlobal
public import Bridge.CuspSNCUniform
public import Bridge.CuspVariableFlag

/-! Discharge the analytic input of the moving-fiber estimate for a
compactly supported class and a primitive vanishing tangentially along
the components of the normal crossing divisor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form Kahler Module
open Disk.Shore Disk.Shore.Compact
open Filter Set Topology
set_option maxHeartbeats 3500000
variable {A : Type} [CommRing A] {F : Fiber A}
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)] [CompactSpace (F.total.pt F.s)]
    (M : F.Mask) (P : LogPole (F.X.pt F.s)) (τ : KForm (F.total.pt F.s))
    {k : ℕ} {p : ℤ} {a γ : Form (F.X.pt F.s)}
local notation "Q" => F.pole_total P
local notation "Z" => F.X.pt F.s
local notation "π₀" => F.down.an F.s

theorem Mask.small_spread {h : ℝ → Form Z} (sh : SNC.Small P h) :
    SNC.Small (Q) (fun u => F.spread M.θ (h u)) := by
  apply SNC.Small.mul_left
  intro n q x hx hz
  let sf := smoothAtAn F.s F.down
  obtain ⟨N,d,C,pd,pC,H⟩ := sh ((π₀) ∘ q) x ((sf _).comp hx) hz
  refine ⟨N,d,C,pd,pC,?_⟩
  filter_upwards [hx.eventually,H] with y hy h'
  intro u pu hu r
  rw [eval_pullGlobal hy]
  exact h' u pu hu r

variable [T2Space (F.X.pt F.s)] [CompactSpace (F.X.pt F.s)] [HasBump (F.X.pt F.s)]

theorem Mask.prepared_of_axes (hp : HasEquation P.r) (zero : ∀ x, P.r x = 0 ↔ x ∈ F.bdry)
    {S : Set Z} (hc : IsCompact S) (dis : Disjoint S F.bdry) (supp : a.SupportedIn S)
    (hg : γ.HasDeg k) (fg : (a + d γ).IsFil p)
    (ad : ∀ x, P.r x = 0 → ∃ (I : Type) (_ : Fintype I) (n : ℕ)
      (e : Chart Z (SNC.Block I n)), x ∈ e.source ∧ SNC.Adapted P γ e) :
    M.Prepared P τ a k p := by
  obtain ⟨h,dh,eq,sh⟩ := SNC.correct P hp hg ad
  obtain ⟨N,δ,pδ,pN,H⟩ := SNC.Small.density_uniform τ (M.small_spread P sh)
  have t : Sᶜ ∈ 𝓝ˢ F.bdry := hc.isClosed.isOpen_compl.mem_nhdsSet.mpr
    (fun _ hx hx' => disjoint_left.mp dis hx' hx)
  obtain ⟨r,pr,low⟩ := P.outer_exists zero t
  refine ⟨N,min δ (min 1 (r/2)),pN,by positivity,?_⟩
  intro u pu hu
  have ⟨ud,u1,ur⟩ : u ≤ δ ∧ u ≤ 1 ∧ u ≤ r/2 := by simpa only [le_min_iff] using hu
  refine ⟨?_,h (u^2),dh _,by rwa [eq],H u pu ud⟩
  intro x hx
  apply supp
  intro hs
  have l := low x (fun q => q hs)
  have w : u^N ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one pu.le u1 (show 1 ≤ N from pN)
  exact (half_lt_self pr).not_ge (l.trans (hx.trans (w.trans ur)))

#print axioms Mask.prepared_of_axes
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
