module
public import Bridge.SeedPacket
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Comparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices

/-! Scale, markings and all prescribed translates on the same fine component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds PeriodBounds.HodgeBounds
open scoped Topology
attribute [local instance] binary
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ} {q : ℕ}

def fine_slip (p : Pair W σ) : Slip W where
  Z := p.Z
  pass := p.pass
  σ := σ
  port := p.link.fine

theorem price_window (q : ℕ) (ha : α ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε lo hi : ℝ, 0 < ε ∧ SchwarzBounds.Window (α + ε * (q:ℝ)^2) lo hi := by
  have hp : 0 < (q:ℝ)^2 + 1 := by positivity
  obtain ⟨ε,hε,he⟩ := exists_between (div_pos (sub_pos.mpr ha.2) hp)
  have hh := (lt_div_iff₀ hp).mp he
  have hb : max (7/10) ((1+ (α + ε * (q:ℝ)^2))/2) < (1:ℝ) :=
    max_lt (by norm_num) (by linarith)
  obtain ⟨lo,hl,hl'⟩ := exists_between hb
  obtain ⟨hi,hhi,hhi'⟩ := exists_between hl'
  exact ⟨ε,lo,hi,hε,add_pos_of_pos_of_nonneg ha.1 (by positivity),hl,hhi,hhi'⟩

theorem trail_schedule (labels : ResidueLabelExistence)
    (h : Trail c k γ α) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {U : Set W.Mark} (hU : U ∈ 𝓝 W.zero) (r : ℝ)
    {ε : ℝ} (he : 0 < ε) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ρ : ∀ n, (c (φ n)).Z.Anchor →* GL (Fin q) ℤ_[2]) (hc : ∀ n, Continuous (ρ n))
    (a : ∀ n, Fin q → (c (φ n)).Z.Anchor) :
    ∃ (ψ : ℕ → ℕ) (s : LogScale u) (b : ℕ → MarkedOrbitBranch W (Option (Fin q))),
      StrictMono ψ ∧ s.height = k.k ∘ φ ∘ ψ ∧
      Scheduled u g (α + ε * (q:ℝ)^2) U r (asScale s) s b ∧
      ∀ n, RowPackets (fine_slip (c (φ (ψ n))).toPair) g (ρ (ψ n))
        (a (ψ n)) ε α (s.height n) (b n) := by
  obtain ⟨L,_,ho⟩ := original_returns h
  have hk := k.grows.comp hφ.tendsto_atTop
  obtain ⟨j,hj,rise⟩ := strictMono_subseq_of_tendsto_atTop hk
  have close := h.closing U hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hφ.comp hj).tendsto_atTop.eventually ((ho.and close).and
      (k.grows.eventually (eventually_gt_atTop r))))
  let ψ := fun n => j (N+n)
  have hψ : StrictMono ψ := fun _ _ hn => hj (Nat.add_lt_add_left hn N)
  have hs := hφ.comp hψ
  let s : LogScale u := ⟨k.k ∘ φ ∘ ψ,(k.grows.comp hs.tendsto_atTop).mono_left hu⟩
  have ht (n) := hN (N+n) (Nat.le_add_right _ _)
  let d := Dispatch.of_prerequisites
  choose b hb using fun n => row_packets labels d (PacketSupply.of_prerequisites d)
    (Roped.of_prerequisites d) (fine_slip (c (φ (ψ n))).toPair) g
    (ρ (ψ n)) (hc _) (a (ψ n)) he.le (one_le_two.trans (k.two _)) (ht n).1.1.1
  refine ⟨ψ,s,b,hψ,rfl,?_,hb⟩
  refine ⟨rfl,⟨trace_asScale s (fun _ => k.two _),fun _ => h.integer _⟩,
    fun _ _ hi => rise (Nat.add_lt_add_left hi N),fun n => (ht n).2,?_,?_,
    fun n => ⟨_,(hb n).home⟩,fun n => (hb n).price⟩
  · intro V hV
    filter_upwards [hs.tendsto_atTop.eventually (h.closing V hV)] with n hn
    exact fun i p => Set.mapsTo_iff_image_subset.mp hn.fine ((hb n).lands i p)
  · exact fun n i p => Set.mapsTo_iff_image_subset.mp (ht n).1.2.fine ((hb n).lands i p)

end AbsoluteHodge.Bridge
