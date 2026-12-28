module
public import Bridge.OrbitRealBell
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Seed

/-! Generate each auxiliary fiber by actual monodromy in that same
punctured line. The dual basis changes are inverse transposes. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems PeriodBounds.HodgeBounds

variable {W : Hall} {I : Type} [DecidableEq I] [Fintype I] {p : ℕ} [Fact p.Prime]
    (C : Cage W) {A : ArithmeticSystem p C.W I} (hi : A.BettiIntegral)
    (S : Set (I → ℤ))

local notation "P" => markedLines C

theorem lineBell_spans
    (hg : ∀ x, C.GeneratesByMonodromy A (C.gate.lift x) S) :
    (lineBell C hi S).Spans := by
  intro y hy
  let a := C.gate.lift ((P).base y)
  let e := aux_loc C hy
  let M := A.shift a (above C y) e
  let L : Submodule ℚ (I → ℚ) := Submodule.span ℚ {v | ∃ z ∈ (P).landing,
    JoinedIn ((P).fiber ((P).base y)) y z ∧ ∃ i : S, v = fun j => (noteAt C hi S i z j : ℚ)}
  change L = ⊤
  suffices hl : ⊤ ≤ L.comap M.val.mulVecLin by
    refine eq_top_iff.mpr ?_
    intro v _
    obtain ⟨u,rfl⟩ := mulVec_surjective_iff_isUnit.mpr M.isUnit v
    exact hl (Submodule.mem_top (x := u))
  rw [← hg ((P).base y)]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,g,hg',rfl⟩
  obtain ⟨x,d,γ,hg'',hp⟩ := Cage.orbit_iff_mark.mp (hg'.inv.conj e)
  obtain ⟨z,ez,hz,join⟩ := above_path C d γ hp
  have hzy : A.shift (above C z) (above C y) (overlap C ez) = M * g⁻¹ * M⁻¹ := by
    subst x
    exact hg''
  have hb : (P).base z = (P).base y := congrArg Prod.fst ez
  have lz : z ∈ (P).landing := (congrArg Prod.snd ez).trans (hy.trans (congrArg (P).aux hb.symm))
  have hM : A.shift _ _ (aux_loc C lz) = M * g := by
    apply mul_left_cancel (a := A.shift (above C z) (above C y) (overlap C ez))
    rw [← A.shift_trans,hzy]
    have he (b : C.W.Mark) (h : C.W.loc b = C.W.loc (above C y)) (r : b = a) :
        A.shift b _ h = M := by subst b; rfl
    rw [he _ _ (congrArg C.gate.lift hb)]
    group
  change M.val *ᵥ (g.val *ᵥ (fun i => (v i : ℚ))) ∈ L
  apply Submodule.subset_span
  refine ⟨z,lz,join,⟨v,hv⟩,?_⟩
  rw [noteAt_eq C hi S _ lz,changeZ_mul,hM,Units.val_mul,mulVec_mulVec]

variable {V : HodgeSystem p C.W I}

def blockOf (h : V.BettiIntegral) (g : C.Generates V) (d : C.Displays V.dual) :
    MarkedBlock (P) I where
  change _ _ e := changeZ h _ _ (overlap C e)
  change_same _ := changeZ_self h _
  change_trans _ _ _ _ _ := changeZ_trans h _ _ _ _ _
  change_local x y e := by
    have hc : Continuous (fun a : (P).Y × (P).Y => (above C a.1,above C a.2)) :=
      ((above_cont C).comp continuous_fst).prodMk ((above_cont C).comp continuous_snd)
    filter_upwards [hc.continuousAt (x := (x,y)) (changeZ_local h _ _ (overlap C e))] with a ha q
    exact ha (overlap C q)
  gen := lineBell C h {v | (V.pull C.gate).Guards v}
  dual := lineBell C (A := V.dual.toArithmeticSystem) (Tool.dual.betti h h)
    {v | (V.dual.pull C.gate).Keeps v}
  spans := lineBell_spans C h _ g
  spans_dual := lineBell_spans C (A := V.dual.toArithmeticSystem) _ _ d
  gen_move := note_move C h _
  dual_move i x y e hx := by
    have hh : V.toArithmeticSystem.dual.BettiIntegral := Tool.dual.betti h h
    have he := note_move C hh {v | (V.dual.pull C.gate).Keeps v} i x y e hx
    rw [changeZ_dual h] at he
    exact he

end AbsoluteHodge.Bridge.Disk
