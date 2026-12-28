module
public import Bridge.Filtered
public import Bridge.SmoothFiltered
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison

/-! Transfer of the projective Hodge filtration along a comparison of sheaf complexes.
The unit square fixes the Betti normalization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic
open OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar

namespace SmoothPeriod
open Analytic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
  (C : Scene X) (e : X ≃ₜ Y) (p : ℤ)

abbrev holo (Y : Type) [TopologicalSpace Y] [Plots Y] := (holDiff Y).cdga.cx

def holoUnit (Y : Type) [TopologicalSpace Y] [Plots Y] :
    (Cubical.constant Y ℂ).Hom (holo Y) :=
  (DiffSpace.holScalar (holLog Y)).constMap.single

def pullConst : (Cubical.constant Y ℂ).Arrow (Cubical.constant X ℂ) :=
  CxSh.Arrow.const (TopSite.map (⟨e, e.continuous⟩ : C(X,Y))) (.id _)

structure HolTransfer where
  total : (holo Y).Arrow (degreeSheaf C.deRham)
  filtered : ((holo Y).cut p).cx.Arrow (degreeSheaf (C.F p).sheaf)
  unit_eq : total.comp (holoUnit Y).arrow = (unit C.toStage).arrow.comp (pullConst e)
  inc_eq : total.comp ((holo Y).cut p).ι.arrow = (degreeHom (C.F p).ι).arrow.comp filtered

theorem HolTransfer.map [MetrizableSpace X] [StronglyLocallyContractibleSpace X]
    (T : HolTransfer C e p) (i : ℤ) (v : (Sing.Betti X ℂ).slice i)
    (z : Betti.sheafCohom ℂ Y i)
    (he : (Betti.sheafPull ℂ (⟨e, e.continuous⟩ : C(X,Y))).H i z = Cubical.equiv X ℂ i v)
    (hy : ∃ y, ((holo Y).cut p).ι.rg.H i y = (holoUnit Y).rg.H i z) :
    v.val ∈ C.step p := by
  obtain ⟨y,hy⟩ := hy
  have h₁ : T.total.rg.comp ((holo Y).cut p).ι.rg =
      (degreeHom (C.F p).ι).rg.comp T.filtered.rg := by
    rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, T.inc_eq,
      CxSh.Arrow.rg_comp]
  have h₂ : T.total.rg.comp (holoUnit Y).rg =
      (unit C.toStage).rg.comp (pullConst e).rg := by
    rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, T.unit_eq,
      CxSh.Arrow.rg_comp]
  apply (mem_step_iff C p i v).mpr
  refine ⟨T.filtered.rg.H i y, ?_⟩
  rw [← Cubical.squareH h₁, hy, Cubical.squareH h₂, ← he]
  rfl

end SmoothPeriod

variable {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π)
    (hp : IsProjective X.π) (s : K →+* ℂ)
local notation "Z" => asQP X hs hp
local notation "Cₛ" => QP.scene (asQP X hs hp) s
open SmoothPeriod

theorem transfer_step [Geo.HodgeComparison] (i p : ℤ)
    (T : HolTransfer (Cₛ) (asQPHomeo X hs hp s) p)
    (v : ((Z).B s ℂ).slice i)
    (hv : cellBetti X hs hp s ℂ i v ∈ (Cell.single X).F s i p) :
    v.val ∈ (Cₛ).step p := by
  let := fiber_metrizable X hs hp s
  let := fiber_slc X hs hp s
  let : MetrizableSpace ((Z).pt s) := (Cₛ).metrizableSpace
  let : StronglyLocallyContractibleSpace ((Z).pt s) := StageCat.space_slc (.of (Cₛ).toStage)
  let z := Cubical.equiv (X.pt (Sp.pt s)) ℂ i (bettiHomeo X hs hp s ℂ i v)
  have zig : Betti.ClassZig
      (Cell.singleB (Sp.pt s) ℂ i X (cellBetti X hs hp s ℂ i v)) z := by
    simp only [cellBetti, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      bettiHomeoLinear_apply]
    exact (fiber_regular X hs hp s).zig_shBet z
  refine HolTransfer.map _ _ _ T i v z ?_ ((Cell.projective_mem_F s i p X zig).mp hv)
  unfold z
  rw [← Cubical.equiv_pull]
  exact congrArg (Cubical.equiv ((Z).pt s) ℂ i)
    ((bettiHomeo_symm_apply X hs hp s ℂ i _).symm.trans
      ((bettiHomeo X hs hp s ℂ i).symm_apply_apply v))

theorem transfer_periods [Geo.HodgeComparison] (b : K →+* Qbar) (p : ℕ)
    (T : HolTransfer ((Z).scene (arch b)) (asQPHomeo X hs hp (arch b)) p) :
    FilteredPeriods X hs hp b p := by
  intro w hw
  let i := 2*(p:ℤ)
  let v := (cellBetti X hs hp (arch b) ℂ i).symm ((Cell.single X).period (arch b) i w)
  have ev : cellBetti X hs hp (arch b) ℂ i v = (Cell.single X).period (arch b) i w :=
    LinearEquiv.apply_symm_apply _ _
  have hv := transfer_step X hs hp (arch b) i p T v
    (ev.symm ▸ (Cell.single X).period_mem_F (arch b) i hw)
  obtain ⟨u,hu⟩ := ((Z).inflateN_bijective ℂ (arch b) i).surjective v
  refine ⟨u, ((Z).mem_realizeN_F b i p u).mpr ?_, ?_⟩
  · rw [hu]
    obtain ⟨a,ha,ea⟩ := hv
    exact ea ▸ (((Z).dRF_tracks (arch b) (asQP_proj X hs hp) p).mem a).mpr ha
  · exact (congrArg (cellBetti X hs hp (arch b) ℂ i) hu).trans ev

end AbsoluteHodge.Bridge
