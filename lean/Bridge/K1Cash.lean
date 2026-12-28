module
public import Bridge.K1Packet
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.SurfaceEstimates
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Descend the actual gates from the stock of algebraic coefficients.
The same wage and the same pole offset work for every gate and mode. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open VolumeComparison.Puiseux
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {q : ArithmeticGates t l} {k X : ℝ} {D M : ℕ} {fixed : FixedList}
    {K : Type} [Field K] [NumberField K] {φ : K →+* qbar}
    {R : CompositeHeights.Rates V} {st : CompositeHeights.Stock} {w : Wage K}

omit [Digit] [NumberField K] in
private lemma down_det {Y : Type} [Fintype Y] [DecidableEq Y] (g : Air Bool K Y)
    (h : (upU φ g).val.det = 1) : g.val.det = 1 := by
  apply up_injective φ
  rw [map_one,RingHom.map_det]
  exact h

omit [Digit] [NumberField K] in
private lemma down_silent {g : Puiseux Bool K} (h : Silent true (up φ g)) :
    Silent true g := fun i hi => h i (by rwa [support_up])

private lemma paid_split (line : Lineup k D l) (j : J)
    (pay : Pay a (bandLimit k D) t.g.vertices q.e q.roster t.g.beats (a.watched t.g)
      t.rw R (M * X) st)
    (store : q.podium.Store V.sheet t.g.vertices t.g.beats φ w R.C st.C)
    (pole : R.C * (1 + t.C) ≤ M) :
    (q.loopData j).Split φ (fun d => w.paid q.e (M*d + st.C)) := by
  have splice {ι : Type} (L : ι → ℕ) (v : ι) (d : ℕ) := q.splice_steps j (line.key j) L v d
  have spec {ι : Type} (L : ι → ℕ) (v : ι) (d : ℕ) :=
    downU_spec φ ((q.loopData j).u L v d) (store.gate (splice L v d).1).1
      (store.gate (splice L v d).2).1
  constructor
  · intro ι L v d
    exact (spec L v d).1
  · intro ι L v d
    apply down_det (φ := φ)
    unfold WindingLayout.LoopData.split
    rw [(spec L v d).1]
    exact det_double ..
  · intro ι L v d
    have le : R.C * ((1+t.C)*d) + st.C ≤ M*d + st.C := by
      rw [← mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ pole) _
    unfold GrowthBudget.Carries WindingLayout.LoopData.split
    rw [(spec L v d).2.1,(spec L v d).2.2]
    exact ⟨(store.gate (splice L v d).1).2.mono (pin_mono q.e le) (fun _ _ => le_rfl) (fun _ _ => le_rfl),
      (store.gate (splice L v d).2).2.mono (pin_mono q.e le) (fun _ _ => le_rfl) (fun _ _ => le_rfl)⟩
  · intro silent ι L v d x y
    have e := (spec L v d).1
    have f := congrArg Inv.inv e
    rw [← map_inv] at f
    constructor
    · apply down_silent (φ := φ)
      exact (congrArg (fun g => Silent true (g.val x y)) e).mpr (pay.still silent (splice L v d).1 x y)
    · apply down_silent (φ := φ)
      exact (congrArg (fun g => Silent true (g.val x y)) f).mpr (pay.still silent (splice L v d).2 x y)

theorem paid_gates (acct : Accounts t a k D M X fixed)
    (line : Lineup k D l) (he : q.e = bandRoot V k D) :
    ∃ field : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑field ⊆ Set.range φ → q.Paid φ M X fixed := by
  obtain ⟨R,ledger⟩ := acct
  obtain ⟨st,pay⟩ := ledger.pay q.roster (line.ok q) q.e he
  obtain ⟨ζ,prim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar q.e.val
  refine ⟨insert ζ st.S,?_⟩
  intro K _ _ φ covers
  obtain ⟨z,hz⟩ := covers (Finset.mem_insert_self ..)
  have hprim : IsPrimitiveRoot z q.e.val := IsPrimitiveRoot.of_map_of_injective
    (f := φ) (hz.symm ▸ prim) φ.injective
  obtain ⟨w,store,total,watch,local_rate⟩ := pay.cash φ
    (fun x hx => covers (Finset.mem_insert_of_mem hx))
  refine ⟨fun d => w.paid q.e (M*d+st.C),?_,fun j => paid_split line j pay store ledger.pole⟩
  refine ⟨⟨z,hprim⟩,⟨st.C,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl,?_,fun _ _ => rfl,
    fun _ => total,?_,?_⟩
  · intro v σ τ h
    exact ⟨(w.local_eq v σ τ h).2,funext fun _ => (w.local_eq v σ τ h).1⟩
  · intro i p hp _
    have hh : R.H ≤ M := le_trans (le_mul_of_one_le_right R.H_pos.le
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) ledger.arch
    exact (watch _ ⟨i,p,hp,rfl⟩).trans hh
  · intro v hv σ _
    obtain ⟨hu,hl⟩ := ledger.fix v hv
    exact (local_rate (fun i => Or.inr (hu i)) v σ).trans hl

end AbsoluteHodge.Bridge.K1
