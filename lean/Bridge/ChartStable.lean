module
public import Bridge.ChartVertical
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open IsLocalRing LineBundle Scheme.IdealSheafData MumfordTate.M.Cultivation
set_option maxHeartbeats 1600000
local notation "Λ" => MvPolynomial ι ℂ
local notation "π₀" => (MvPolynomial.C : ℂ →+* Λ)
local notation "A₀" => Y.baseChange (Sp.map π₀)
local notation "p₀" => SFT.Cart.hom (Y.cart (Sp.map π₀))

variable (d : ι → Y.X.Raw) {J : Y.X.IdealSheafData}
    {v : ι → ℂ} (sn : Y.π.SNC (fun _ : Unit => J))
    (st : ∀ y, J.stalk y = Ideal.span {Y.π.linCombo v d y})

include sn st in
theorem stable [IsProper Y.π] {I : (Y.baseChange (Sp.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))).X.IdealSheafData}
    (e : ∀ x, I.stalk x = Ideal.span {total Y d x}) :
    ∃ p : Λ, MvPolynomial.eval v p ≠ 0 ∧ ∀ x, IsUnit (Sp.raw p ((A₀).π x)) →
        (A₀).π.SNCAt x (fun _ : Unit => I) := by
  have : IsProper (A₀).π := MorphismProperty.of_isPullback (P := @IsProper)
    (Y.cart (Sp.map π₀)).pb inferInstance
  let s : Sp ℂ := Classical.arbitrary (PrimeSpectrum ℂ)
  let w := Sp.map (MvPolynomial.eval v) s
  have good (z : (A₀).X) (hz : (A₀).π z = w) :
      (A₀).π.SNCAt z (fun _ : Unit => I) := by
    let x := ((A₀).X.ptOs z).map (residue ((A₀).X.Os z))
    have eq : x.support = z := (Scheme.pt.support_map ..).trans (support_ptOs _)
    rw [← eq] at hz ⊢
    refine Seed.sncAt_sameJet x ((sn.baseChange (Y.cart (Sp.map π₀)).pb).sncAt _) ?_
    exact fun _ => .inr ⟨_,_,stalk_section _ st _,e _,fun a => vert_total v s d x a hz⟩
  obtain ⟨U,mem,hu⟩ := exists_snc_restrict good
  obtain ⟨_,⟨p,rfl⟩,hp,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (U.isOpen.mem_nhds mem)
  have hn := (PrimeSpectrum.mem_basicOpen p w).mp hp
  refine ⟨p,fun he => hn ?_,fun x hx => (snc_restrict_iff U).mp hu x (sub ?_)⟩
  · change MvPolynomial.eval v p ∈ (s : PrimeSpectrum ℂ).asIdeal
    rw [he]
    exact Ideal.zero_mem _
  · rw [Sp.raw_unit_iff] at hx
    exact (PrimeSpectrum.mem_basicOpen ..).mpr hx

#print axioms stable
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
