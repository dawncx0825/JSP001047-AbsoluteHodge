module
public import Bridge.OrbitRealTwoCopies

/-! A nonzero monodromy-stable subsystem modulo ambient classes fills
the quotient. The Picard--Lefschetz generator only has to satisfy
the sharp condition on relative cohomology. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open OAI.NumberTheory.Transcendence MumfordTate.M

variable {H E K : Type} [AddCommGroup H] [Module ℚ H]
    [AddCommGroup E] [Module ℚ E]
    (δ : H →ₗ[ℚ] E) (L : Submodule ℚ H) (T : K → H ≃ₗ[ℚ] H)
    (ρ : K → E ≃ₗ[ℚ] E) (compat : ∀ k x, δ (T k x) = ρ k (δ x))
    (closed : ∀ k x, x ∈ L → T k x ∈ L)
    (amb : LinearMap.ker δ ≤ L)
    (live : ∃ x ∈ L, δ x ≠ 0)
    (sharp : SharpVariation ρ)

include compat closed amb live sharp in
theorem variation_line :
    ∃ m, (∀ x, T m x - x ∈ L) ∧
      ∀ e, (∀ g, ρ m (ρ g e) = ρ g e) → e = 0 := by
  obtain ⟨m,⟨f,hf⟩,fix⟩ := sharp
  obtain ⟨x,hx,hne⟩ := live
  obtain ⟨k,hk⟩ := not_forall.mp (mt (fix (δ x)) hne)
  let z := T k x
  have hz : z ∈ L := closed k x hx
  have nz : f (δ z) ≠ 0 := by
    intro e
    have b := hf _ e
    rw [show z = T k x from rfl,compat] at b
    exact hk b
  refine ⟨m,fun y => ?_,fix⟩
  let c := f (δ y) / f (δ z)
  have u := hf (δ y - c • δ z) (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
  rw [map_sub,map_smul] at u
  have h : T m y - y - c • (T m z - z) ∈ L := by
    apply amb
    rw [LinearMap.mem_ker,map_sub,map_smul,map_sub,map_sub,compat,compat,smul_sub,
      sub_eq_zero]
    exact sub_eq_sub_iff_sub_eq_sub.mp u
  simpa using
    L.add_mem h (L.smul_mem c (L.sub_mem (closed m z hz) hz))

variable [Module.Finite ℚ H] (B : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
    (pres : ∀ k x y, B (T k x) (T k y) = B x y)
    (ns : ∀ y, (∀ x, B x y = 0) → y = 0)
    (rich : ∀ y, δ y = 0 → (∀ x, δ x = 0 → B x y = 0) → y = 0)

include compat closed amb live sharp pres ns rich in
theorem exhaust : L = ⊤ := by
  have inj : Function.Injective B.flip := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun y h =>
      ns y fun x => DFunLike.congr_fun h x
  have onto : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨m,d,fix⟩ := variation_line δ L T ρ compat closed amb live sharp
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)
  intro f hf
  obtain ⟨y,rfl⟩ := onto f
  have hy : ∀ x ∈ L, B x y = 0 := (Submodule.mem_dualAnnihilator _).mp hf
  have hy' (k : K) (x : H) (hx : x ∈ L) : B x (T k y) = 0 := by
    have h : L.map (T k).toLinearMap = L :=
      Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.mpr
        fun z hz => closed k z hz) ((T k).finrank_map_eq L).ge
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp (h.symm ▸ hx)
    exact (pres k z y).trans (hy z hz)
  have δy : δ y = 0 := by
    apply fix
    intro k
    rw [← compat,← compat]
    apply congrArg δ
    apply inj
    ext x
    obtain ⟨x,rfl⟩ := (T m).surjective x
    simp only [LinearMap.flip_apply,pres]
    have u := hy' k _ (d x)
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at u
    exact u.symm
  have eq := rich y δy fun x hx => hy x (amb hx)
  rw [eq,map_zero]
  exact zero_mem _

end AbsoluteHodge.Bridge.Disk.Projection
