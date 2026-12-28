module
public import Bridge.K1Radial
public import Bridge.K1Physical
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileBounds

/-! The grip changes labels, so it preserves both bounds in the payout.
The subsequent cap translation cancels the lower endpoint exactly. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating Arena
open OAI.Analysis.Harmonic DigitWindows MarkedSystems Puiseux
open scoped Alphabet

variable [Digit] [Arena.Facts] {V : Chapel} {E : Type} {a : ℕ → Hour V E} {i : ℕ}
  {A B : Arena} {m : Motifs V A} {t : Therm} {e : E} {pick : (a i).Choice e}
  {s : ℂ} {d φ : ℝ} {N : ℕ} {p : Plan (a i).SectorChart N}
  {z : V.J × Fin N} {ε : ℝ}

def SlotPayout (t : Therm) (m : Motifs V A) (p : Plan (a i).SectorChart N)
    (pick : (a i).Choice e) (d : ℝ) (s : ℂ) (φ : ℝ) (z : V.J × Fin N) (ε : ℝ) :=
  Payout t (m z.1 (p.bin z).r ((a i).perch pick z.1 s (q (sectorW d φ))))
    (width (Keys (V.RankI z.1) ((p.bin z).r.high 0))) ε

lemma moved_payout (h : A = B) (pay : SlotPayout (a := a) (i := i) t m p pick d s φ z ε) :
    ∃ x : B (p.M V.RankI z),
      p.light V.RankI z (moved (a := a) (i := i) h ((a i).notesOn t m pick d) s φ) =
        B.shift x (-t.l) ∧
      Payout t x (width (AllReal (fun _ : Unit => V.RankI z.1) → Word ((p.bin z).r.high 0))) ε := by
  subst B
  let g := (p.bin z).g
  let w := sectorW d φ
  let y := (a i).perch pick z.1 s (q w)
  have hp := Payout.thru pay (ccontraAdd (Word (p.bin z).r) (g.code pick s w y)).symm
  have hwidth : width (AllReal (fun _ : Unit => V.RankI z.1) → Word ((p.bin z).r.high 0)) =
      width (Keys (V.RankI z.1) ((p.bin z).r.high 0)) := by
    apply width_congr
    let e : (Σ _ : Unit, V.RankI z.1) ≃ V.RankI z.1 :=
      ⟨fun x => x.2,fun x => ⟨(),x⟩,fun _ => rfl,fun _ => rfl⟩
    exact Equiv.arrowCongr (e.prodCongr (Equiv.refl Bool)) (Equiv.refl _)
  exact ⟨_,rfl,hwidth ▸ hp⟩

variable [OriginalSpaceLaws] {k J δ : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ) {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf V.RankI) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A) {u : Spin → ℂ} {angle : Spin → ℝ}

set_option maxHeartbeats 660000 in
theorem slot_radial {θ : Spin} (h : A = c.fuel.A)
    (hJ : 0 ≤ J) (hd : 0 < δ) (small : t.width * (2*J + t.width) * ε < δ^2)
    (pay : SlotPayout (a := a) (i := i) t m p pick d (u θ) (angle θ) z (ε * Real.log k)) :
    let song := moved (a := a) (i := i) h ((a i).notesOn t m pick d)
    let S := slotStudy ℓ σ g I (fun x => song (u x) (angle x)) J t.width z
    ∀ᶠ b in I.season.L, |S.radial b θ - S.amp b.n| ≤ δ := by
  intro song S
  obtain ⟨x,hx,hp⟩ := moved_payout h pay
  let inst : AddCommGroup S.X := (inferInstance : AddCommGroup (p.M V.RankI z))
  refine radial_of_payout (s := S) (t := t) (x := x) (one_lt_two.trans_le c.large) hJ rfl hd small ?_ hp
  change thaw I.G J (p.light V.RankI z (song (u θ) (angle θ))) = debut I.G t J x
  unfold song thaw debut
  rw [hx,Arena.shift_shift,neg_add_eq_sub]

end AbsoluteHodge.Bridge.K1
