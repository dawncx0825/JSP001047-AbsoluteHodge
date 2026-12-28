module

public import Bridge.GermCDGA
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ComplexSheaf
public import OAI.NumberTheory.Transcendence.Geo.Log.HolDiagram

/-! The image of holomorphic forms in the smooth de Rham stalk.
For the units log structure, logarithmic generators are ordinary
differentials multiplied by inverses of holomorphic units. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Analytic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
  (C : Scene X)

/-- Holomorphy on functions suffices for the whole algebra of forms. -/
theorem germHol_of_generators (x : X) {A : Type} [CommRing A]
    (D : Diff (Prelog.units A)) (f : D.cdga.Hom (germCDGA C.toStage x))
    (hf : ∀ a : A, f.f (D.of a) ∈ C.hol x) (w : D.Forms) :
    f.f w ∈ C.hol x := by
  have hd (a : A) : f.f (D.Dx a) ∈ C.hol x := by
    rw [← D.d_of, f.map_d]
    exact (C.hol x).d_mem (hf a)
  have hm (a b : D.Forms) (ha : f.f a ∈ C.hol x) (hb : f.f b ∈ C.hol x) :
      f.f (a*b) ∈ C.hol x := by
    rw [map_mul]
    exact C.hol_cup x _ ha _ hb
  induction w using D.forms_induction with
  | of a => exact hf a
  | Dx a => exact hd a
  | Dlog a =>
    have he : D.of (↑(a⁻¹ : Aˣ) : A) * D.Dx (a : A) = D.Dlog a := by
      rw [show D.Dx (a : A) = D.of (a : A) * D.Dlog a from D.Dx_α a,
        ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rw [← he]
    exact hm _ _ (hf _) (hd _)
  | mul a b ha hb => exact hm a b ha hb
  | add a b ha hb =>
    rw [map_add]
    exact (C.hol x).add_mem ha hb

variable (e : X ≃ₜ Y)
  (h : ∀ x (u : Y → ℂ), HolAt u (e x) → C.HolAt (Salon ℂ) (u ∘ e) x)
  (x : X)
  (f : ((holDiff Y).stalk (e x)).cdga.Hom (germCDGA C.toStage x))
  (hf : ∀ a : HolOs (e x), f.f (((holDiff Y).stalk (e x)).of a) =
    C.germ x (C.fn (a.rep ∘ e)))

include h hf

theorem germHol (a : ((holDiff Y).stalk (e x)).Forms) : f.f a ∈ C.hol x := by
  apply germHol_of_generators C x ((holDiff Y).stalk (e x)) f _ a
  intro u
  rw [hf]
  have hu := (h x _ (HolOs.holAt_rep u)).holo_fn
  exact (C.germ_mem_hol hu.good).mpr hu

/-- In the holomorphic stalk the total degree cutoff implies the smooth
Hodge cutoff. No quasi-isomorphism assumption on the comparison is needed. -/
theorem germHol_filtered {p i : ℤ} (hi : p ≤ i)
    {a : ((holDiff Y).stalk (e x)).Forms}
    (ha : a ∈ ((holDiff Y).stalk (e x)).cdga.deg i) :
    f.f a ∈ C.F p x :=
  (C.hol_mem_F (germHol C e h x f hf a)).mpr
    (((germCDGA_deg C.toStage x).mp (f.map_mem ha)).mem_tail hi)

end AbsoluteHodge.Bridge.SmoothPeriod
