module
public import Polar.GeoOrbit
public import Polar.CommonKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup

/-! Move the twisted dyadic action to total complex Betti cohomology.
All degree restrictions use the same global operator. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)
local notation "S" => X.pt (arch b)

def totalAct (σ : GalAbs ℚ) : End ℂ (Betti S ℂ) :=
  let e := LinearEquiv.ofBijective _ (X.inflate_bijective ℂ (arch b))
  e.toLinearMap ∘ₗ ((X.realize b).twist (0+(p:ℤ))).rhoC σ ∘ₗ e.symm.toLinearMap

theorem totalAct_inflate (σ : GalAbs ℚ) (x) :
    totalAct X b p σ (inflate S ℂ x) =
      inflate S ℂ (((X.realize b).twist (0+(p:ℤ))).rhoC σ x) := by
  let e := LinearEquiv.ofBijective _ (X.inflate_bijective ℂ (arch b))
  change e (((X.realize b).twist (0+(p:ℤ))).rhoC σ (e.symm (e x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem totalAct_slice (σ : GalAbs ℚ) (j : ℤ) (x) :
    totalAct X b p σ (inflateN S ℂ j x).val =
      (inflateN S ℂ j (((X.realizeN b j).twist p).rhoC σ x)).val := by
  have h := ((X.hom_sliceIn (l := ⊤) b j).twist p).galC
  rw [coe_inflateN, coe_inflateN, totalAct_inflate, zero_add,
    eventually_top.mp h σ]

theorem totalAct_deg (σ : GalAbs ℚ) (j : ℤ) (x) (hx : (Betti S ℂ).Deg j x) :
    (Betti S ℂ).Deg j (totalAct X b p σ x) := by
  obtain ⟨u,hu⟩ := (X.inflateN_bijective ℂ (arch b) j).surjective ⟨x,DG.mem_slice.mpr hx⟩
  have e : (inflateN S ℂ j u).val = x := congrArg Subtype.val hu
  rw [← e, totalAct_slice]
  exact DG.mem_slice.mp (Subtype.property _)

variable {X} {Y : QP R} (i : X ⟶ Y)

theorem totalAct_cup (a : (Y.B (arch b) ℂ).slice 2)
    (hline : ∀ᶠ σ in 𝓝 1, ∃ c : ℂ, c ≠ 0 ∧
      totalAct Y b 0 σ a.val = c • a.val) :
    ∀ᶠ σ in 𝓝 (1 : GalAbs ℚ), ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
      totalAct X b p σ (bCup S ℂ (bPull (i.cont (arch b)) ℂ a.val) x) =
        c • bCup S ℂ (bPull (i.cont (arch b)) ℂ a.val) (totalAct X b p σ x) := by
  obtain ⟨z,hz⟩ := (Y.inflate_bijective ℂ (arch b)).surjective a.val
  have h := (X.pair_seat_cup b).twist 0 p
  have ht := (i.hom_seat b).twist 0
  filter_upwards [hline, (pair_galC h).filter_mono (nhds_le_seat b),
    ht.galC.filter_mono (nhds_le_seat b)] with σ hs hcup hpull
  obtain ⟨c,hc,he⟩ := hs
  refine ⟨c,hc,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := (X.inflate_bijective ℂ (arch b)).surjective x
  rw [← hz, totalAct_inflate, Nat.cast_zero, zero_add] at he
  have E := congrArg (inflate S ℂ)
    (hcup ((bPull (i.cont (arch b)) ℚ).overQ.baseChange ℂ z) u)
  rw [← hpull, inflate_bCup, inflate_bPull, he, ← totalAct_inflate, inflate_bCup,
    inflate_bPull, hz] at E
  rw [(bPull_linear _ ℂ ℂ).map_smul, (bCup_bilinear _ ℂ).smul_left] at E
  rw [totalAct_inflate, zero_add]
  exact E.symm

end AbsoluteHodge.Polar
