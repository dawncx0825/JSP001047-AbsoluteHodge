module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
public import Bridge.Move
public import Polar.Family

/-! Between algebraic embeddings the actual dyadic comparison transports the
span of rational Hodge classes. Membership in this span alone gives no
descent of the transported coordinates to the rationals. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing AbsoluteHodge.Polar
open scoped Topology

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (X : QP K) (p : ℕ) (b : K →ₐ[ℚ] Qbar)
local notation "m" => (2*(p:ℤ))

def inDyadicSpan (x : (X.B (arch b.toRingHom) ℚ_[2]).slice m) : Prop :=
  ∃ y ∈ (hodgeSpace (weightZero X b.toRingHom p)).baseChange ℚ_[2],
    inflateN (X.pt (arch b.toRingHom)) ℚ_[2] m y = x

omit [FiniteDimensional ℚ K] in
theorem span_iff_fixed (hp : X.Proj) (x : (X.B (arch b.toRingHom) ℚ_[2]).slice m) :
    inDyadicSpan X p b x ↔
    ∀ᶠ t in 𝓝 (1 : GalAbs ℚ), cycl₂ t ^ (p:ℤ) •
      (X.gact b.toRingHom ℚ_[2] t).slice m x = x := by
  obtain ⟨y,rfl⟩ := (X.inflateN_bijective ℚ_[2] (arch b.toRingHom) m).surjective x
  rw [inDyadicSpan]
  simp only [(X.inflateN_bijective ℚ_[2] (arch b.toRingHom) m).injective.eq_iff,
    exists_eq_right, hodge_span_dyadic X b.toRingHom p hp]
  apply eventually_congr
  filter_upwards with t
  rw [← (X.inflateN_bijective ℚ_[2] (arch b.toRingHom) m).injective.eq_iff
    (a := (weightZero X b.toRingHom p).ρ t y) (b := y)]
  simp only [weightZero, twist_ρ, LinearMap.smul_apply, map_smul, X.inflateN_realizeN_ρ]

variable {b} {c : K →ₐ[ℚ] Qbar} {s : GalAbs ℚ}

theorem passage_span (hp : X.Proj) (h : move s b.toRingHom = c.toRingHom)
    (x : (X.B (arch b.toRingHom) ℚ_[2]).slice m) (hx : inDyadicSpan X p b x) :
    inDyadicSpan X p c ((passage (.of X) ℚ_[2] h).slice m x) :=
  (span_iff_fixed X p c hp _).mpr
    (fixed_passage X p h x ((span_iff_fixed X p b hp _).mp hx))

omit [FiniteDimensional ℚ K] in
theorem passage_exists (u v : K →ₐ[ℚ] Qbar) :
    ∃ t : GalAbs ℚ, move t u.toRingHom = v.toRingHom := by
  obtain ⟨t, ht⟩ := BSD.exists_gal_postcomp u v
  exact ⟨t, RingHom.ext ht⟩

/-- For the specified input class, the twisted transport at 2 belongs to
the dyadic span of Hodge classes at the new embedding. -/
theorem twisted_span (hp : X.Proj) (h : move s b.toRingHom = c.toRingHom)
    (v : (X.B (arch b.toRingHom) ℚ).slice m)
    (hv : emb ℂ v ∈ (X.realizeN b.toRingHom m).F p) :
    inDyadicSpan X p c (cycl₂ s ^ (p:ℤ) • (passage (.of X) ℚ_[2] h).slice m
      (inflateN (X.pt (arch b.toRingHom)) ℚ_[2] m (emb ℚ_[2] v))) := by
  have hx : inDyadicSpan X p b
      (inflateN (X.pt (arch b.toRingHom)) ℚ_[2] m (emb ℚ_[2] v)) :=
    ⟨_, (emb_mem _).mpr (show v ∈ hodgeSpace (weightZero X b.toRingHom p)
      from hodge_weightZero X b.toRingHom p hv), rfl⟩
  obtain ⟨y,hy,he⟩ := passage_span X p hp h _ hx
  exact ⟨_, Submodule.smul_mem _ (cycl₂ s ^ (p:ℤ)) hy, by rw [map_smul, he]⟩

end AbsoluteHodge.Bridge
