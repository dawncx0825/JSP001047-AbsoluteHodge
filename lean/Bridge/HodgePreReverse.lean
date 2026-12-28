module
public import Bridge.HodgePreCuts
public import Bridge.HodgePreSpread

/-! Equality of both Hodge filtrations for every ground field, including
the original embedding of a field of positive transcendence degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar SmoothPeriod

variable {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π)
    (hp : IsProjective X.π) (s : K →+* ℂ)
local notation "Z" => asQP X hs hp
local notation "C" => Cell.single X

theorem cell_mh (i p : ℤ) (v : ((Z).B s ℂ).slice i)
    (hv : cellBetti X hs hp s ℂ i v ∈ (C).F s i p) :
    v.val ∈ ((Z).MH s).F p := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  obtain ⟨u,hu,eu⟩ := transfer_step X hs hp s i p (schemeTransfer X hs hp s p) v hv
  exact eu ▸ (((Z).dRF_tracks s (asQP_proj X hs hp) p).mem u).mpr hu

theorem cell_parts (i p q : ℤ) (h : p+q=i+1)
    (x : ((Z).B s ℂ).slice i) :
    ∃ u v : ((Z).B s ℂ).slice i,
      cellBetti X hs hp s ℂ i u ∈ (C).F s i p ∧
      cellBetti X hs hp s ℂ i v ∈ (C).F s i q ∧
      x = u + (Sing.bCoeff _ (starRingEnd ℂ).toAddMonoidHom).slice i v := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let := fiber_metrizable X hs hp s
  let := fiber_slc X hs hp s
  let E := bettiHomeo X hs hp s ℂ i
  have cut (j : ℤ) (v : ((Z).B s ℂ).slice i) (hv : inCut j (E v)) :
      cellBetti X hs hp s ℂ i v ∈ (C).F s i j := by
    let z := Cubical.equiv (X.pt (Sp.pt s)) ℂ i (E v)
    have zig : Betti.ClassZig
        (Cell.singleB (Sp.pt s) ℂ i X (cellBetti X hs hp s ℂ i v)) z := by
      simp only [cellBetti, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        bettiHomeoLinear_apply]
      exact (fiber_regular X hs hp s).zig_shBet z
    exact (Cell.projective_mem_F s i j X zig).mpr hv
  let := asQP_proj X hs hp
  let : CompactSpace (X.pt (Sp.pt s)) := (asQPHomeo X hs hp s).compactSpace
  obtain ⟨τ⟩ := Analytic.Kahler.projective_kForm (Sp.pt s) X.π
  obtain ⟨u,v,hu,hv,e⟩ := hol_parts τ i p q h (E x)
  obtain ⟨a,rfl⟩ := E.surjective u
  obtain ⟨b,rfl⟩ := E.surjective v
  refine ⟨a,b,cut p a hu,cut q b hv,E.injective ?_⟩
  rw [map_add,e]
  exact congrArg (E a + ·) (bettiHomeo_coeff X hs hp s ℂ i _ b).symm

theorem mh_cell (i p : ℤ) (v : ((Z).B s ℂ).slice i)
    (hv : v.val ∈ ((Z).MH s).F p) :
    cellBetti X hs hp s ℂ i v ∈ (C).F s i p := by
  obtain ⟨x,y,hx,hy,e⟩ := cell_parts X hs hp s i p (i+1-p) (by omega) v
  let z := (Sing.bCoeff _ (starRingEnd ℂ).toAddMonoidHom).slice i y
  have ez : v.val - x.val = z.val := sub_eq_iff_eq_add.mpr
    (congrArg Subtype.val (e.trans (add_comm x z)))
  have hn : z.val ∈ ((Z).MH s).F p := by
    rw [← ez]
    exact (((Z).MH s).F p).sub_mem hv (cell_mh X hs hp s i p x hx)
  have hg : z.val ∈ ((Z).MH s).G (i+1-p) :=
    ((Z).MH_real s).f _ (cell_mh X hs hp s i _ y hy)
  have dz := DG.mem_slice.mp z.property
  have hw := (Z).MH_projBound s (asQP_proj X hs hp) le_rfl dz
  have zero : z.val = 0 := ((Z).MH_bounds s).w_bot (show i-1 < i by omega) dz
    (((Z).MH_good s).sep i p ⟨⟨Submodule.mem_sup_right hn,Submodule.mem_sup_right hg⟩,hw⟩)
  have eq : v = x := Subtype.ext (sub_eq_zero.mp (ez.trans zero))
  rwa [eq]

end AbsoluteHodge.Bridge
