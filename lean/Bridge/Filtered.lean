module
public import Bridge.Cell
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge

/-! Reduction to the period images of filtered de Rham classes.
The arithmetic action here is still Plate's geometric action, expressed
in the original single-cell coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar

variable {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π)
    (hp : IsProjective X.π) (b : K →+* Qbar) (p : ℕ)
local notation "Z" => asQP X hs hp
local notation "m" => (2*(p:ℤ))
local notation "C" => Cell.single X

def cellInflate (E : Type) [Field E] [CharZero E] :=
  (cellBetti X hs hp (arch b) E m).toLinearMap ∘ₗ
    Sing.inflateN ((Z).pt (arch b)) E m

def FilteredPeriods : Prop :=
  ∀ w ∈ (C).FD m p, (C).period (arch b) m w ∈
    (((Z).realizeN b m).F p).map (cellInflate X hs hp b p ℂ)

theorem filtered_hodge (h : FilteredPeriods X hs hp b p)
    (v : (C).HB (Sp.pt (arch b)) ℚ m)
    (hv : (C).castB (Sp.pt (arch b)) m ℚ ℂ v ∈ (C).F (arch b) m p) :
    ExtQ.emb ℂ ((cellBetti X hs hp (arch b) ℚ m).symm v) ∈
      ((Z).realizeN b m).F p := by
  have le : (C).F (arch b) m p ≤
      (((Z).realizeN b m).F p).map (cellInflate X hs hp b p ℂ) :=
    ((C).F_le_iff (arch b) m p _).mpr (fun _ hw => h _ hw)
  obtain ⟨z,hz,he⟩ := le hv
  have hinj : Function.Injective (cellInflate X hs hp b p ℂ) :=
    (cellBetti X hs hp (arch b) ℂ m).injective.comp
      ((Z).inflateN_bijective ℂ (arch b) m).injective
  refine hinj (a₁ := z) (a₂ := ExtQ.emb ℂ ((cellBetti X hs hp (arch b) ℚ m).symm v)) ?_ ▸ hz
  rw [he]
  simp only [cellInflate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    cellBetti_extend, LinearEquiv.apply_symm_apply]

theorem cell_finite (h : FilteredPeriods X hs hp b p)
    (v : (C).HB (Sp.pt (arch b)) ℚ m)
    (hv : (C).castB (Sp.pt (arch b)) m ℚ ℂ v ∈ (C).F (arch b) m p) :
    geometricOrbitFinite (Z) b p ((cellBetti X hs hp (arch b) ℚ m).symm v) :=
  scheme_orbit X hs hp b p _ (filtered_hodge X hs hp b p h v hv)

end AbsoluteHodge.Bridge
