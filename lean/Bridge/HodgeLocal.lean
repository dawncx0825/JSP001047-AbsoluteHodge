module
public import Bridge.HodgeProject

/-! Transpose of the rank-one Hodge endomorphism, on the actual
lattice of the twisted dual with a scalar summand. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet Topology
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
local notation "Z₂" => ℤ_[2]
local notation "Key" => InsertionMatch.Key
variable {I : Type} [Fintype I] [DecidableEq I] {W : Hall}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H]

def retractZ (w : I → ℤ) : Matrix (Option I) (Option I) ℤ :=
  of fun i j => if i.isSome then 0 else mark w j

omit [DecidableEq I] [Fintype I] in
theorem retractZ_map (w : I → ℤ) :
    (retractZ w)ᵀ.map (Int.cast : ℤ → Z₂) = insertRow w * projOne I := by
  ext i j
  cases j <;> simp [retractZ,insertRow,projOne,mul_apply]

variable {X : Panel 2 W I} {p : ℤ} {w : I → ℤ}

theorem retractZ_filter (hw : (fun i => (w i : ℂ)) ∈ (X.fiber W.zero).F p) :
    Maps ((rowPanel X p).fiber W.zero).F ((rowPanel X p).fiber W.zero).F
      ((retractZ w).map (Int.cast : ℤ → ℂ)) := by
  intro j x hx
  rw [rowPanel_steps]
  constructor
  · intro hj
    have eq := rowPanel_hodge (X := X) (p := p) (s := W.zero) hw x
      (((rowPanel X p).fiber W.zero).opposed.antiF (show 1 ≤ j by omega) hx)
    simpa [Matrix.mulVec,Matrix.row,retractZ,dotProduct] using eq
  · convert Submodule.zero_mem _ using 1
    ext i
    simp [Matrix.mulVec,retractZ,dotProduct]

def fixedPack (X : Panel 2 W I) (p : ℤ) (u : Ultrafilter ℕ) :=
  Pack.one (0 : Option I → ℤ) (fuse u fun _ => ((rowPanel X p).fiber W.zero).F)

theorem at_origin (t : Tint S K N) (hw : (fun i => (w i : ℂ)) ∈ (X.fiber W.zero).F p)
    (valid : (fixedPack X p S.U).Valid N) :
    t.C.Map (fun j => copP (H j) (insertRow w))
      (t.C.forward (fun j => copP (H j) (projOne I)) (t.obj H (fixedPack X p S.U)))
      (t.obj H (fixedPack X p S.U)) := by
  have arrow : (fixedPack X p S.U).Arrow K (fixedPack X p S.U)
      (matrixGerm S.U fun _ => retractZ w) := by
    refine ⟨.constGerm _,weight_zero _,fun _ => ?_⟩
    exact fuse_maps (M := fun _ => (retractZ w).map (Int.cast : ℤ → ℂ))
      (Eventually.of_forall fun _ => retractZ_filter (X := X) hw)
  rw [t.C.arrow_forward_iff]
  refine (t.aimed H _ valid valid arrow).congr fun j => ?_
  rw [← copP_int,← copP_mul]
  exact congrArg (copP (H j)) (retractZ_map w)

variable {D : Type} {b : ℕ → MarkedOrbitBranch W D} {i : D}
    (int : (rowPanel X p).toArithmeticSystem.Integral)
    (pick : ∀ j, Pick (b j).leaf i)
local notation "R" => PanelScreen.screen int 0

theorem diagonal_score : ((R).score S b pick).pack = ((R).score S b pick).diag := by
  apply Pack.ext
  · rfl
  · funext j
    fin_cases j <;> rfl

theorem local_arrow (sound : (rowPanel X p).Sound) (fit : (R).Fits N)
    (hw : (fun j => (w j : ℂ)) ∈ (X.fiber W.zero).F p)
    (hz : Accurate K (fun j => (b j).plays (pick j))) (t : Tint S K N) :
    t.C.Map (fun j => copP (H j) (insertRow w))
      (t.C.forward (fun j => copP (H j) (projOne I)) (t.obj H ((R).score S b pick).pack))
      (t.obj H ((R).score S b pick).pack) := by
  have v : (fixedPack X p S.U).Valid N :=
    fun _ => fuse_fits (Eventually.of_forall fun _ => (Filter.Eventually.self_of_nhds fit).1)
  obtain ⟨d,hd⟩ := exists_gt (max t.c 0)
  have near := hz.nearby (Moves.hodge sound) t.ξ
  have e : t.obj H (fixedPack X p S.U) = t.obj H ((R).score S b pick).pack := by
    apply nearby_obj t v (hz.score_valid (X := R) fit) rfl ((le_max_left ..).trans_lt hd)
    rw [diagonal_score]
    exact fun r => near r ((le_max_right ..).trans_lt hd)
  rw [← e]
  exact at_origin t hw v

#print axioms local_arrow
end AbsoluteHodge.Bridge.RankTest
