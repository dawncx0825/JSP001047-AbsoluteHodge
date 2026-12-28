module
public import Bridge.GateConfiguration
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Choose the direction and the member independently in the same
line bundle. All three transversality tests hold at the generic
point, and hence over one common open of the original base. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle

open PeriodBounds.MarkedSystems
variable {R B : Type} [CommRing R] [CommRing B] {a : ℕ}
open scoped nonZeroDivisors

variable [IsDomain R] [Infinite R] [Algebra ℚ R] (M : AffineCompactification R)

theorem gate_open {a : ℕ} (dim : M.d = 2*a)
    {L : (ambient M).X.Line} (ha : L.IsVeryAmple (ambient M).π) :
    ∀ᶠ n : ℕ in atTop, ∃ (h g : (ambient M).X.Raw) (I : (ambient M).X.IdealSheafData)
        (U : (Sp R).Opens), (U : Set (Sp R)).Nonempty ∧
      (L^n).Reg h ∧ (L^n).Reg g ∧ (∀ x, I.stalk x = Ideal.span {g x}) ∧
      ∀ {B : Type} [CommRing B] (φ : R →+* B), (∀ x, Sp.map φ x ∈ U) →
        Nonempty (Configuration (M.baseChange φ) a ((cylinderMap M φ).rawMap h)) ∧
        (ambient (M.baseChange φ)).π.SNC
          (fun i => (Option.elim i I (withMarkers M)).comap (cylinderMap M φ)) := by
  let K := FractionRing R
  let ψ := algebraMap R K
  have sq := cylinder_square M ψ
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have := projective (M.baseChange ψ)
  have := IsProjective.isProper (ambient (M.baseChange ψ)).π
  have := (snc M).smooth
  have := M.ft
  let t : Sp K := (Sp.pt (RingHom.id K)).support
  have loc := bijective_mapOs_localization R⁰ t
  have inj := IsFractionRing.injective R K
  have hd := marker_snc M (Sp.map (algebraMap ℚ R))
  filter_upwards [pattern_over ψ inj M dim ha,eventually_gt_atTop 0] with n good pos
  obtain ⟨h,J,T,W,rh,hJ,sn,pat,fg,af,aw,v⟩ := good
  obtain ⟨g,I,rg,hI,cut⟩ := transverse_on_fiber sq inj hd (ha.pow pos)
  have fg₁ : ∀ i, (Option.elim i I (withMarkers M)).FG := by
    rintro (_|i)
    · exact fg_line rg hI
    · exact hd.fg i
  have fg₂ : ∀ i, (Option.elim i J (boundary M)).FG := by
    rintro (_|i)
    · exact fg_line rh hJ
    · exact (snc M).fg i
  obtain ⟨U,hu,su⟩ := cut.exists_snc_restrict sq (D := fun i => Option.elim i I (withMarkers M)) fg₁ loc
  obtain ⟨V,hv,sv⟩ := sn.exists_snc_restrict sq (D := fun i => Option.elim i J (boundary M)) fg₂ loc
  obtain ⟨A,ha,sa⟩ := pat.exists_snc_restrict sq (D := pattern M T W) fg loc
  refine ⟨h,g,I,U ⊓ (V ⊓ A),⟨_,hu,hv,ha⟩,rh,rg,hI,?_⟩
  intro B _ φ inside
  have b := cylinder_square M φ
  exact ⟨configure M φ hJ
    (snc_over_open b V ((snc_restrict_iff V).mp sv) (fun i => (inside i).2.1))
    (snc_over_open b A ((snc_restrict_iff A).mp sa) (fun i => (inside i).2.2)) af aw v,
    snc_over_open b U ((snc_restrict_iff U).mp su) (fun i => (inside i).1)⟩

#print axioms gate_open
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
