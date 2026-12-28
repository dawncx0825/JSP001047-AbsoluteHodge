module
public import Bridge.HodgeProject
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Construction
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof

/-! Specialize SeedPacket and SeedSchedule to two labels, allowing a
full reduction of any rank without reindexing the geometric lattice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds PeriodBounds.HodgeBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open scoped Topology
attribute [local instance] binary
variable {W : Hall} {ι : Type} [Fintype ι] {I : Type} [DecidableEq I] [Fintype I]

def residue {Z : Hall} (m : ℕ) (ρ : Z.Anchor →* GL I ℤ_[2]) (t : Z.Anchor) :=
  GeneralLinearGroup.map (PadicInt.toZModPow m) (ρ t)

structure PairPackets (s : Slip W) (v : ι → W.A)
    (ρ : s.Z.Anchor →* GL I ℤ_[2]) (a : Fin 1 → s.Z.Anchor)
    (ε α K : ℝ) (b : MarkedOrbitBranch W (Option (Fin 1))) : Prop where
  home : b.HomeAt none
  price : b.Price v (α + ε * (Fintype.card I:ℝ)^2) K
  lands : b.In (s.mark '' s.port.disk)
  origin : ∀ p : Pick b.leaf none, ∃ t : s.Z.Anchor,
    b.jump p = pullAnchor s.pass t ∧ residue (depth ε K) ρ t = 1
  jumps : ∀ i (p : Pick b.leaf (some i)), ∃ t : s.Z.Anchor,
    b.jump p = pullAnchor s.pass t ∧
      residue (depth ε K) ρ t = residue (depth ε K) ρ (a i)

theorem pair_packets (labels : ResidueLabelExistence) (d : Dispatch)
    (supply : PacketSupply) (back : Roped) (s : Slip W) (v : ι → W.A)
    (ρ : s.Z.Anchor →* GL I ℤ_[2]) (hρ : Continuous ρ)
    (a : Fin 1 → s.Z.Anchor) {ε α K : ℝ} (he : 0 ≤ ε) (hk : 1 ≤ K)
    (offer : s.port.Offers s.pass v (FineCost K α)) :
    ∃ b, PairPackets s v ρ a ε α K b := by
  obtain ⟨u,hu⟩ := labels.exists_residueLabel ρ (depth ε K) ⟨ρ,rfl,hρ⟩ 1
  obtain ⟨C⟩ := d.exists_etaleActionCover u.M
  have := (d.slopes C).domain
  obtain ⟨c,ret,cheap⟩ := offer C.T
  obtain ⟨mass,nets⟩ := supply.all s C c (u.tags a) ret
  obtain ⟨w,-,full⟩ := nets _ le_rfl
  obtain ⟨b,home,⟨j,δ⟩,ht,jump⟩ := back.twig w none id
  refine ⟨b, home _ rfl, ?_, ?_, ?_, ?_⟩
  · unfold MarkedOrbitBranch.Price
    rw [δ,show b.pt ∘ v = fun i => b.pt (v i) from rfl,ht]
    have deg := (Nat.cast_le (α := ℝ)).mpr (labels.bound u)
    rw [← (d.slopes C).degree] at deg
    have le := deg.trans (Tune.depth_le he hk (Fintype.card I))
    have hδ := mass w full j
    refine ((div_le_iff₀' c.pos).mp cheap).trans
      (mul_le_mul hδ ?_ (by positivity) (c.pos.le.trans hδ))
    rw [Real.rpow_add (zero_lt_one.trans_le hk), mul_comm (_ ^ α)]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  · intro i p
    obtain ⟨x,t,e,-⟩ := jump i p
    exact e.symm ▸ ⟨_, Subtype.property (w.z _ x), rfl⟩
  · intro p
    obtain ⟨x,t,-,ha,hb⟩ := jump none p
    refine ⟨t,hb,?_⟩
    change u.M.act t u.base = u.base at ha
    have eq := congrArg u.label ha
    rwa [u.label_act,hu,mul_one] at eq
  · intro i p
    obtain ⟨x,t,-,ha,hb⟩ := jump (some i) p
    refine ⟨t,hb,?_⟩
    change u.M.act t u.base = u.M.act (a i) u.base at ha
    have eq := congrArg u.label ha
    rwa [u.label_act,u.label_act,hu,mul_one,mul_one] at eq

variable {σ : Type} [Fintype σ] {g : ι → W.A} {idx : σ → ι}
  {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}

theorem paired_schedule (labels : ResidueLabelExistence)
    (h : Trail c k γ α) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {U : Set W.Mark} (hU : U ∈ 𝓝 W.zero) (r : ℝ)
    {ε : ℝ} (he : 0 < ε) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ρ : ∀ n, (c (φ n)).Z.Anchor →* GL I ℤ_[2]) (hc : ∀ n, Continuous (ρ n))
    (a : ∀ n, Fin 1 → (c (φ n)).Z.Anchor) :
    ∃ (ψ : ℕ → ℕ) (s : LogScale u) (b : ℕ → MarkedOrbitBranch W (Option (Fin 1))),
      StrictMono ψ ∧ s.height = k.k ∘ φ ∘ ψ ∧
      Scheduled u g (α + ε * (Fintype.card I:ℝ)^2) U r (asScale s) s b ∧
      ∀ n, PairPackets (fine_slip (c (φ (ψ n))).toPair) g (ρ (ψ n))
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
  choose b hb using fun n => pair_packets labels d (PacketSupply.of_prerequisites d)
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

#print axioms paired_schedule
end AbsoluteHodge.Bridge.RankTest
