module
public import Bridge.MeasureEtale
public import Bridge.EquivariantFixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriodFormula

/-! Only the unfiltered p-adic isomorphism and measurements are needed
for the two comparisons. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups Arith.Local MumfordTate MumfordTate.Spec Cell
variable (pp : Deep.PP) [pp.Basic]

theorem equivariant_of_measures (hm : M.Measures (Geometric pp) tateSys B.BAppend) :
    AllRat (Geometric pp) (fun _ _ _ X => X.EquivariantPeriod) := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : ArtinKit := ArtinKit.assembled
  intro n _ _ X hx
  refine RSys.Pred.generate_le ?_ RSys.EquivariantPeriod.tensorClosed _ _ _ _ hx
  rintro n _ _ _ ⟨Y,i,r,rfl⟩
  have he := etale_of_measures pp hm _ ((sysRule pp ⊥).geometric_rat r)
  have eq (p : Nat.Primes) (ι) :
      (r.sys pp ⊥).ppD p ι = r.pPeriod pp p ι :=
    RSys.ppD_eq _ _ _ (r.sys_pp pp ⊥ p ι).symm
  refine ⟨he,?_,?_,?_⟩
  · intro p ι
    rw [eq, Frames.sys_pp]
    rfl
  · intro p ι σ
    rw [eq, eq, Frames.sys_rhoAdic]
    exact r.pPeriod_conjugate pp .rat .rat r rfl ι fun x =>
      (mem_GK _).mp σ.2 _ ((LandsIn.rat (K := ⊥) (s := algebraMap ℚ ℂ)).mem x)
  · intro p ι g
    rw [eq, eq]
    exact r.pPeriod_post pp .rat ι g

theorem basic_comparison (hm : M.Measures (Geometric pp) tateSys B.BAppend) :
    ComparisonInputs (Geometric pp) tateSys where
  closed := geoClosed_geometric pp
  measure := hm.trivial
  etale := etale_of_measures pp hm
  fixed X hx := rationalPeriods_of_fixed _
    (Unfiltered.fixed _ _ (geoClosed_geometric pp) tateSys_etTate hm tateSys_tateSquare
      (equivariant_of_measures pp hm) X hx)
  perm := by
    let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
    let : ArtinKit := ArtinKit.assembled
    intro L _ _
    let s := algebraMap ℚ ℂ
    let r := artinFrames L s
    refine ⟨r.sys pp ⊥, fun j => artinEval L (r.d j), (sysRule pp ⊥).geometric_rat r, ?_⟩
    exact ⟨artinFrames_period L s,fun _ => rfl,fun p => artin_slots p L s,fun _ _ => rfl⟩

theorem basic_algebraic (hm : M.Measures (Geometric pp) tateSys B.BAppend) :
    AlgebraicCase :=
  algebraic_transfer (basic_comparison pp hm) (geometric_reads pp (tate_of_measures pp hm))

theorem basic_target (hm : M.Measures (Geometric pp) tateSys B.BAppend)
    (hl : HasLifts) : JSP001047 :=
  (target_of_lifts hl).mpr (basic_algebraic pp hm)

end AbsoluteHodge.Bridge
