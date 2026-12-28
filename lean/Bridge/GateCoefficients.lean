module
public import Bridge.GateBilinear
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle
variable {R 𝕜 : Type} [CommRing R] [Infinite R] [Field 𝕜] (φ : R →+* 𝕜) (inj : Function.Injective φ)
variable {X Y : Scheme.{0}} {u : Y ⟶ X} {f : X ⟶ Sp R}
    {p : Y ⟶ Sp 𝕜} (sq : IsPullback u p f (Sp.map φ))
    {κ ι : Type} [Fintype ι] [QuasiCompact p]

omit [Infinite R] [QuasiCompact p] in
theorem jet_family (L : X.Line) (h : L.IsVeryAmple f) (pb : IsPullback u p f (Sp.map φ)) :
    ∃ (η : Type) (_ : Fintype η) (s : η → X.Raw), (∀ i, L.Reg (s i)) ∧
      ∀ y, p.JetSeparatesAt y (fun i => u.rawMap (s i)) := by
  obtain ⟨η,fin,s,hs,e⟩ := isVeryAmple_iff.mp h
  have : IsImmersion (prod.lift p (u ≫ hs.hom)) :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (isPullback_prodLift_of_isPullback pb _) e
  exact ⟨η,Fintype.ofFinite _,s,hs.reg,(hs.hasCoords.comp u).jetSeparatesAt p⟩

include inj sq in
theorem transverse_rows {D : κ → X.IdealSheafData} (hd : p.SNC (fun i => (D i).comap u))
    (L : ι → X.Line) (ha : ∀ i, (L i).IsVeryAmple f) :
    ∃ (t : ι → X.Raw) (T : ι → X.IdealSheafData), (∀ i, (L i).Reg (t i)) ∧
      (∀ i x, (T i).stalk x = Ideal.span {t i x}) ∧
      p.SNC (Sum.elim (fun i => (D i).comap u) (fun i => (T i).comap u)) := by
  choose η fin s hs hj using fun i => jet_family φ (L i) (ha i) sq
  let := fin
  obtain ⟨c,W,_,sn,hW⟩ := subring_rows φ inj (L := fun i => u.lineMap (L i))
    p (fun i j => u.rawMap (s i j)) hd (fun i j => (hs i j).pull u) hj
    (Q := fun _ => True) (.of_forall fun _ => trivial)
  let t (i) := ∑ j, f.spCoord (c ⟨i,j⟩) * s i j
  have rt (i) : (L i).Reg (t i) := f.reg_sum_spCoord (hs i) _
  choose T ht using fun i => exists_ideal_line (rt i)
  refine ⟨t,T,rt,ht,?_⟩
  have e : W = fun i => (T i).comap u := by
    funext i
    apply ext_stalk
    intro y
    rw [hW,stalk_section u (ht i)]
    unfold t
    rw [coeff_pull sq]
    rfl
  rw [← e]
  exact sn

#print axioms jet_family
#print axioms transverse_rows
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
