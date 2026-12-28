module
public import Bridge.SeedTwist
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.MarkedComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Construction

/-! A single marked family of packets for any chosen translates on a
continuous quotient representation. No stability of the quotient under
the Hodge filtration is assumed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds PeriodBounds.HodgeBounds
attribute [local instance] binary
variable {W : Hall} {ι : Type} [Fintype ι] {q : ℕ}

def modAction {Z : Hall} (m : ℕ) (ρ : Z.Anchor →* GL (Fin q) ℤ_[2]) (t : Z.Anchor) :=
  GeneralLinearGroup.map (PadicInt.toZModPow m) (ρ t)

structure RowPackets (s : Slip W) (v : ι → W.A)
    (ρ : s.Z.Anchor →* GL (Fin q) ℤ_[2]) (a : Fin q → s.Z.Anchor)
    (ε α K : ℝ) (b : MarkedOrbitBranch W (Option (Fin q))) : Prop where
  home : b.HomeAt none
  price : b.Price v (α + ε * (q:ℝ)^2) K
  lands : b.In (s.mark '' s.port.disk)
  origin : ∀ p : Pick b.leaf none, ∃ t : s.Z.Anchor,
    b.jump p = pullAnchor s.pass t ∧ modAction (depth ε K) ρ t = 1
  jumps : ∀ i (p : Pick b.leaf (some i)), ∃ t : s.Z.Anchor,
    b.jump p = pullAnchor s.pass t ∧
      modAction (depth ε K) ρ t = modAction (depth ε K) ρ (a i)

theorem row_packets (labels : ResidueLabelExistence) (d : Dispatch)
    (supply : PacketSupply) (back : Roped) (s : Slip W) (v : ι → W.A)
    (ρ : s.Z.Anchor →* GL (Fin q) ℤ_[2]) (hρ : Continuous ρ)
    (a : Fin q → s.Z.Anchor) {ε α K : ℝ} (he : 0 ≤ ε) (hk : 1 ≤ K)
    (offer : s.port.Offers s.pass v (FineCost K α)) :
    ∃ b, RowPackets s v ρ a ε α K b := by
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
    rw [Fintype.card_fin,← (d.slopes C).degree] at deg
    have le := deg.trans (Tune.depth_le he hk q)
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

end AbsoluteHodge.Bridge
