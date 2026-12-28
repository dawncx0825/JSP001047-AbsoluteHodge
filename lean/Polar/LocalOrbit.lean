module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.LocallyConstant.Basic

/-!
A local fixed vector has finite orbit on a compact subgroup on which the
multiplication law holds.  This accommodates realizations whose operators
are defined on the entire ambient group but act only on a subgroup.
-/

public section
namespace AbsoluteHodge.Polar
open Filter Topology

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} {r : G → V → V} {x : V}

/-- No topology on the vector space is needed.  Pull the neighborhood of the
identity back along the map sending `b` to `a⁻¹ * b` at each point `a` of `H`. -/
theorem orbit_locallyConstant
    (hmul : ∀ ⦃a b⦄, a ∈ H → b ∈ H → r (a * b) x = r a (r b x))
    (hfix : ∀ᶠ g in 𝓝 (1 : G), r g x = x) :
    IsLocallyConstant (fun a : H => r a.val x) := by
  intro S
  refine isOpen_iff_mem_nhds.mpr ?_
  intro a ha
  have ht : Tendsto (fun b : H => a.val⁻¹ * b.val) (𝓝 a) (𝓝 (1 : G)) := by
    have hc : Continuous (fun b : H => a.val⁻¹ * b.val) :=
      continuous_const.mul continuous_subtype_val
    simpa only [inv_mul_cancel] using hc.tendsto a
  refine (ht.eventually hfix).mono ?_
  intro b hb
  have he : r b.val x = r a.val x := by
    simpa only [mul_inv_cancel_left, hb] using
      hmul a.property (H.mul_mem (H.inv_mem a.property) b.property)
  change r b.val x ∈ S
  rw [he]
  exact ha

/-- Compactness is required only of the subgroup carrying the action. -/
theorem orbit_finite_of_fixed (hc : IsCompact (H : Set G))
    (hmul : ∀ ⦃a b⦄, a ∈ H → b ∈ H → r (a * b) x = r a (r b x))
    (hfix : ∀ᶠ g in 𝓝 (1 : G), r g x = x) :
    (Set.range (fun a : H => r a.val x)).Finite := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  exact (orbit_locallyConstant hmul hfix).range_finite

/-- Reflect local fixedness through an injective scalar extension.  The
comparison need only intertwine the operators locally at the given vector. -/
theorem orbit_finite_of_change {s : G → W → W} {i : V → W}
    (hc : IsCompact (H : Set G))
    (hmul : ∀ ⦃a b⦄, a ∈ H → b ∈ H → r (a * b) x = r a (r b x))
    (hi : Function.Injective i)
    (hcmp : ∀ᶠ g in 𝓝 (1 : G), s g (i x) = i (r g x))
    (hfix : ∀ᶠ g in 𝓝 (1 : G), s g (i x) = i x) :
    (Set.range (fun a : H => r a.val x)).Finite := by
  apply orbit_finite_of_fixed hc hmul
  filter_upwards [hcmp, hfix] with g hg h
  exact hi (hg.symm.trans h)

/-- An alternative for compact ambient groups, requiring no proof that `H`
is closed. On each member of a finite cover the orbit map is constant on
its intersection with `H`. -/
theorem subgroup_orbit_finite [CompactSpace G]
    (hmul : ∀ ⦃a b⦄, a ∈ H → b ∈ H → r (a * b) x = r a (r b x))
    (hfix : ∀ᶠ g in 𝓝 (1 : G), r g x = x) :
    (Set.range (fun a : H => r a.val x)).Finite := by
  have cover (c : G) : ∃ U ∈ 𝓝 c, ∀ a ∈ U, ∀ b ∈ U, r (a⁻¹ * b) x = x := by
    have ht : Tendsto (fun z : G × G => z.1⁻¹ * z.2) (𝓝 (c,c)) (𝓝 (1 : G)) := by
      have hc : Continuous (fun z : G × G => z.1⁻¹ * z.2) :=
        continuous_fst.inv.mul continuous_snd
      simpa only [inv_mul_cancel] using hc.tendsto (c,c)
    obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp (ht.eventually hfix)
    exact ⟨u ∩ v, inter_mem hu hv, fun a ha b hb => h (a := (a,b)) ⟨ha.1, hb.2⟩⟩
  choose U hU he using cover
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun c _ => hU c)
  let S (c : G) : Set V := {y | ∃ a : H, a.val ∈ U c ∧ r a.val x = y}
  have hs (c : G) : (S c).Subsingleton := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    symm
    simpa only [mul_inv_cancel_left, he c _ ha _ hb] using
      hmul a.property (H.mul_mem (H.inv_mem a.property) b.property)
  apply (t.finite_toSet.biUnion (t := S) (fun c _ => (hs c).finite)).subset
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, ha⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ a.val))
  exact Set.mem_iUnion₂.mpr ⟨c, hc, a, ha, rfl⟩

/-- In a compact ambient group, local fixedness after scalar extension
suffices even when the subgroup carrying the action is not closed. -/
theorem subgroup_orbit_finite_of_change [CompactSpace G] {s : G → W → W} {i : V → W}
    (hmul : ∀ ⦃a b⦄, a ∈ H → b ∈ H → r (a * b) x = r a (r b x))
    (hi : Function.Injective i)
    (hcmp : ∀ᶠ g in 𝓝 (1 : G), s g (i x) = i (r g x))
    (hfix : ∀ᶠ g in 𝓝 (1 : G), s g (i x) = i x) :
    (Set.range (fun a : H => r a.val x)).Finite := by
  apply subgroup_orbit_finite hmul
  filter_upwards [hcmp, hfix] with g hg h
  exact hi (hg.symm.trans h)

end AbsoluteHodge.Polar
