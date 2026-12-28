module
public import Bridge.Periods
public import AbsoluteHodge.Statement

/-! The input is the actual Hodge predicate from the project statement.
The orbit is taken for the Plate geometric action at 2. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Module Sing OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar

variable {K : Type} [Field K] [Algebra ℚ K]
    (X : SchFT K) (hs : Smooth X.π) (hp : IsProjective X.π) (p : ℕ)
local notation "Z" => asQP X hs hp
local notation "m" => (2*(p:ℤ))

section
variable [Algebra.IsAlgebraic ℚ K] (i : K →ₐ[ℚ] ℂ)
local notation "b" => AlgHom.toRingHom (point i)

def plateClass (v : AbsoluteHodge.Betti (Cell.single X) m i) :
    ((Z).B (arch b) ℚ).slice m :=
  (cellBetti X hs hp (arch b) ℚ m).symm
    (cast (congrArg (fun s : K →+* ℂ => ↥((Cell.single X).HB (Sp.pt s) ℚ m))
      (arch_point i).symm) v)

omit [Algebra.IsAlgebraic ℚ K] in
theorem cast_hodge (v : AbsoluteHodge.Betti (Cell.single X) m i) (hv : Hodge X p i v)
    {s : K →+* ℂ} (he : i.toRingHom = s) :
    (Cell.single X).castB (Sp.pt s) m ℚ ℂ
      (cast (congrArg (fun t : K →+* ℂ => ↥((Cell.single X).HB (Sp.pt t) ℚ m)) he) v)
        ∈ (Cell.single X).F s m p := by
  subst s
  exact hv

theorem plateClass_filtered (v : AbsoluteHodge.Betti (Cell.single X) m i) (hv : Hodge X p i v) :
    emb ℂ (plateClass X hs hp p i v) ∈ ((Z).realizeN b m).F p := by
  exact filtered_hodge X hs hp b p (projective_filtered_periods X hs hp b p) _
    (cast_hodge X p i v hv (arch_point i).symm)

theorem hodge_plate_orbit (v : AbsoluteHodge.Betti (Cell.single X) m i) (hv : Hodge X p i v) :
    geometricOrbitFinite (Z) b p (plateClass X hs hp p i v) :=
  scheme_orbit X hs hp b p _ (plateClass_filtered X hs hp p i v hv)

end

theorem hodge_plate_field [FiniteDimensional ℚ K] :
    ∃ L : FiniteGaloisIntermediateField ℚ Qbar, ∀ (i : K →ₐ[ℚ] ℂ),
      (point i).fieldRange ≤ L.toIntermediateField ∧
      ∀ g ∈ L.toIntermediateField.fixingSubgroup,
        ∀ v : AbsoluteHodge.Betti (Cell.single X) m i, Hodge X p i v →
          let b := (point i).toRingHom
          let w := inflateN ((Z).pt (arch b)) ℚ_[2] m (emb ℚ_[2] (plateClass X hs hp p i v))
          cycl₂ g ^ (p : ℤ) • ((Z).gact b ℚ_[2] g).slice m w = w := by
  obtain ⟨L,hL⟩ := scheme_field X hs hp p
  exact ⟨L, fun i => ⟨(hL i).1, fun g hg v hv =>
    (hL i).2 g hg _ (plateClass_filtered X hs hp p i v hv)⟩⟩

/-- Any chosen extension of the embedding change gives a vector in the
dyadic span. This assertion does not require choosing a rational preimage. -/
theorem hodge_plate_span [FiniteDimensional ℚ K]
    (i j : K →ₐ[ℚ] ℂ) {s : GalAbs ℚ}
    (h : move s (point i).toRingHom = (point j).toRingHom)
    (v : AbsoluteHodge.Betti (Cell.single X) m i) (hv : Hodge X p i v) :
    inDyadicSpan (Z) p (point j) (cycl₂ s ^ (p:ℤ) •
      (passage (.of (Z)) ℚ_[2] h).slice m
        (inflateN ((Z).pt (arch (point i).toRingHom)) ℚ_[2] m
          (emb ℚ_[2] (plateClass X hs hp p i v)))) :=
  twisted_span (Z) p (asQP_proj X hs hp) h _ (plateClass_filtered X hs hp p i v hv)

end AbsoluteHodge.Bridge
