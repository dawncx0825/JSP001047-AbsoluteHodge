module
public import Bridge.OrbitRealModel
public import Bridge.OrbitRealBubble
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing

/-! The ordinary locus of the pointed arc is a rational principal
open. Adapted from the trial-locus construction for a different
principal open in FamArc. -/
@[expose] public noncomputable section
set_option maxHeartbeats 550000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)

def evaluate (z : ℂ) : (Sp ℚ[X]).pt ℂ := Sp.pt (aeval z).toRingHom

lemma exists_cut (U : (Sp ℚ[X]).Opens) :
    ∃ p : ℚ[X], ∀ y : Sp ℚ[X], y ∈ U ↔ IsUnit (Sp.raw p y) := by
  let I : Ideal ℚ[X] := PrimeSpectrum.vanishingIdeal (U.compl : Set (Sp ℚ[X]))
  let p := Submodule.IsPrincipal.generator I
  have h : Ideal.span {p} = I := Ideal.span_singleton_generator _
  have he : Scheme.IdealSheafData.vanishingIdeal U.compl = Sp.ideal (Ideal.span {p}) := by
    rw [h,Sp.vanishingIdeal_eq_ideal]
  refine ⟨p,fun y => ?_⟩
  have hy := Sp.mem_support_ideal (Ideal.span {p}) y
  rw [Ideal.span_singleton_le_iff_mem,← he,SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal _)] at hy
  rw [Sp.raw_unit_iff]
  exact (not_iff_not.mp <| hy.trans not_not.symm)

structure Route (b : Bubble σ) where
  Y : Scheme.{0}
  l : Y ⟶ Sp ℚ[X]
  u : Y ⟶ P σ
  [imm : IsOpenImmersion l]
  safe : ∀ y, IsUnit (Sp.raw D.q (u y))
  p : ℚ[X]
  locus : ∀ y, y ∈ range l ↔ IsUnit (Sp.raw p y)
  agrees (z : ℂ) (x : Y.pt ℂ) : l.pt x = evaluate z →
    aeval z b.Q ≠ 0 ∧ P.coordinates σ (u.pt x) = b.val z
  hits (z : ℂ) : z ∈ b.safe D.good → (evaluate z).support ∈ range l

attribute [instance] Route.imm

theorem route (b : Bubble σ) : Nonempty (D.Route b) := by
  let U := (Sp ℚ[X]).unitOpen (Sp.raw b.Q)
  have unit (z) : IsUnit (U.ι.spCoord b.Q z) :=
    (isUnit_rawMap U.ι _ z).mpr (Scheme.isUnit_of_mem_unitOpen z.property)
  obtain ⟨u,hu⟩ := Trial.exists_match unit
  let W := u ⁻¹ᵁ (P σ).unitOpen (Sp.raw D.q)
  obtain ⟨p,hp⟩ := exists_cut (W.ι ≫ U.ι).opensRange
  refine ⟨⟨_,W.ι ≫ U.ι,W.ι ≫ u,
    fun z => Scheme.isUnit_of_mem_unitOpen z.property,p,hp,
    fun z x h => (hu.comp W.ι).val x z h,fun z hz => ?_⟩⟩
  have mem : (evaluate z).support ∈ U :=
    (Sp.regAt_raw ..).mem_unitOpen.mpr ((Trial.cx_unit ..).mpr hz.1)
  obtain ⟨x,hx⟩ := (mem_range_pt_iff U.ι (evaluate z)).mpr ⟨⟨_,mem⟩,rfl⟩
  have hw : x.support ∈ W := by
    apply (Sp.regAt_raw ..).mem_unitOpen.mpr
    rw [← support_pt,← D.mem_good,(hu.val x z hx).2]
    exact hz.2
  rw [← hx,support_pt]
  exact ⟨⟨_,hw⟩,rfl⟩

namespace Route
variable {D} {b : Bubble σ} (R : D.Route b)

theorem cx (z : ℂ) :
    (evaluate z).support ∈ range R.l ↔ aeval z R.p ≠ 0 := by
  rw [R.locus]
  exact Trial.cx_unit ..

theorem points (z : ℂ) :
    z ∈ b.safe D.good ↔ aeval z R.p ≠ 0 := by
  rw [← R.cx]
  refine ⟨R.hits _,fun h => ?_⟩
  obtain ⟨x,hx⟩ := (mem_range_pt_iff R.l _).mpr h
  obtain ⟨hn,e⟩ := R.agrees z x hx
  refine ⟨hn,?_⟩
  rw [← e,D.mem_good,support_pt]
  exact R.safe _

end Route
end AbsoluteHodge.Bridge.Disk.Ambient.Centered
