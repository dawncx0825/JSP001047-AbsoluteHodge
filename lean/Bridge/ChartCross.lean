module
public import Bridge.ChartPlane
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open Scheme.IdealSheafData

theorem span_replace {R : Type} [CommRing R] (x y c : R) :
    (⨆ i : Option Unit, Ideal.span {(Option.elim i x fun _ => y)}) =
      Ideal.span (range (fun i : Option Unit => Option.elim i (x+c*y) fun _ => y)) := by
  rw [Ideal.span_range_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    have a := le_iSup (fun i : Option Unit => Ideal.span {Option.elim i (x+c*y) (fun _ => y)}) none
    have b := le_iSup (fun i : Option Unit => Ideal.span {Option.elim i (x+c*y) (fun _ => y)}) (some ())
    rintro (_ | _)
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      simpa using sub_mem ((Ideal.span_singleton_le_iff_mem _).mp a)
        (Ideal.mul_mem_left _ c ((Ideal.span_singleton_le_iff_mem _).mp b))
    · exact b
  · apply iSup_le
    have a := le_iSup (fun i : Option Unit => Ideal.span {Option.elim i x (fun _ => y)}) none
    have b := le_iSup (fun i : Option Unit => Ideal.span {Option.elim i x (fun _ => y)}) (some ())
    rintro (_ | _)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (add_mem ((Ideal.span_singleton_le_iff_mem _).mp a)
        (Ideal.mul_mem_left _ c ((Ideal.span_singleton_le_iff_mem _).mp b)))
    · exact b

theorem rotated {D : Option Unit → Y.X.IdealSheafData} {z : Y.X}
    (h : Y.π.SNCAt z D) (a b c : Y.X.Os z)
    (ma : ¬ IsUnit a) (mb : ¬ IsUnit b)
    (st : ∀ i, (D i).stalk z = Ideal.span {Option.elim i a (fun _ => b)})
    {J : Y.X.IdealSheafData} (e : J.stalk z = Ideal.span {a+c*b}) :
    Y.π.SNCAt z (fun _ : Unit => J) := by
  let u := fun i : Option Unit => Option.elim i (a+c*b) fun _ => b
  have hc : Y.π.Coord z u := by
    apply h.coord_of_span (e := id) Function.injective_id
    · simp only [support_iSup,TopologicalSpace.Closeds.mem_iInf]
      intro j
      rw [mem_support_iff_stalk_ne_top,st,ne_eq,Ideal.span_singleton_eq_top]
      cases j
      · exact ma
      · exact mb
    · rw [stalk_iSup]
      simp only [id_eq,st]
      exact span_replace a b c
  exact SNCAt.of_coord (fun _ => (J.qcAt_stalk _).fgAt) hc
    (e := fun _ => none) (Function.injective_of_subsingleton _) (fun _ => e)

#print axioms rotated
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
