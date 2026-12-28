module
public import Bridge.AlgebraicTransfer
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCr
public import Bridge.ArtinSlots
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Transport

/-! Use the actual frame rule and Tate system. No hypotheses about the
coordinate matrices of the input scheme or the Artin companions remain. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups Arith.Local MumfordTate MumfordTate.Spec Cell
variable (pp : Deep.PP)

theorem geometric_reads (ht : Geometric pp ⊥ tateSys) : ReadsSchemes (Geometric pp) := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : ArtinKit := ArtinKit.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  intro Y _ _ j
  obtain ⟨m,⟨r⟩⟩ := Cell.Frames.Existence.assemblyStep.fin (Cell.single Y)
    (Algebra.ofId ℚ ℂ).toRingHom (2*(j:ℤ))
  refine ⟨m,r,(r.sys pp ⊥).tateTwist tateSys j,
    ((geoClosed_geometric pp).tens ⊥).tateTwist
      ((sysRule pp ⊥).geometric_rat r) ht _,?_,?_⟩
  · apply readsTwist_of_slots
    · intro p σ
      rw [Frames.sys_rho, Frames.lens_et, Frames.etAt_eq_etTrans r p σ .rat]
      rfl
    · intro p σ
      rw [gl1_val,tateSys_rho_apply,twistFactor,pow_one]
      rfl
  · rw [RSys.tateTwist_P,gl_smul_val, Units.val_zpow_eq_zpow_val, zpow_natCast]
    rfl

theorem geometric_measured
    (hm : M.Measures (Geometric pp) tateSys B.BAppend)
    (hd : AllRat (Geometric pp) (fun _ _ _ X => X.IsDeRham)) :
    Measured (Geometric pp) tateSys where
  closed := geoClosed_geometric pp
  measure := hm
  tate := tateSys_etTate
  square := tateSys_tateSquare
  deRham := hd
  perm := by
    let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
    let : ArtinKit := ArtinKit.assembled
    intro L _ _
    let s := algebraMap ℚ ℂ
    let r := artinFrames L s
    refine ⟨r.sys pp ⊥, fun j => artinEval L (r.d j), (sysRule pp ⊥).geometric_rat r, ?_⟩
    exact ⟨artinFrames_period L s,fun _ => rfl,fun p => artin_slots p L s,fun _ _ => rfl⟩

theorem tate_of_measures (hm : M.Measures (Geometric pp) tateSys B.BAppend) :
    Geometric pp ⊥ tateSys := by
  have h := (geoClosed_geometric pp).tens ⊥
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.1 (hm two (RSys.unit ⊥ (RI ⊥)) h.unit)
  have pow (a : ℕ) (ha : d ≤ a) : Geometric pp ⊥ (tateSys.linePow a) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hg,_,_,hs⟩ := hd a ha
    have hx := h.subquotient hg hs
    rwa [RSys.tateTwist,RSys.unit_lineTwist] at hx
  have hq := h.lineTwist (pow (d+1) (Nat.le_succ _)) (h.dual (pow d le_rfl))
  rw [← RSys.linePow_neg,← RSys.linePow_add,
    show ((d+1 : ℕ) : ℤ) + -(d:ℤ) = 1 by omega,RSys.linePow_one] at hq
  exact hq

theorem concrete_algebraic
    (hm : M.Measures (Geometric pp) tateSys B.BAppend)
    (hd : AllRat (Geometric pp) (fun _ _ _ X => X.IsDeRham)) : AlgebraicCase :=
  algebraic_transfer (geometric_measured pp hm hd).comparison (geometric_reads pp (tate_of_measures pp hm))

theorem concrete_target
    (hm : M.Measures (Geometric pp) tateSys B.BAppend)
    (hd : AllRat (Geometric pp) (fun _ _ _ X => X.IsDeRham))
    (hl : HasLifts) : JSP001047 :=
  (target_of_lifts hl).mpr (concrete_algebraic pp hm hd)

end AbsoluteHodge.Bridge
