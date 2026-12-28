module
public import Bridge.AffineTraceLine
public import Bridge.OrbitRealSound
public import Bridge.OrbitRealEffective

/-! Work with the original positive degree system and a single line.
Use the dual only after passing to the compactly supported quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Kronecker
set_option maxHeartbeats 1200000
variable {W : Hall} {p : ℕ} [Fact p.Prime]
    {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq K] [Fintype K]


theorem sq_ident {X Y : HodgeSystem p W I}
    (ar : ∀ s t r, Y.tr s t r = X.tr s t r)
    (mh : ∀ s u, (Y.fiber s).action u = (X.fiber s).action u) : X.SQ Y := by
  let f : X.Map Y := {
    β := 1
    ar := fun s t r => by simp [ar]
    morph := fun s => isHom_of_intertwine _ (fun u => by simp [mh]) }
  have h : f.Mono := by
    intro x y e
    simpa [f] using e
  exact h.sq

private lemma dual_add {F : Type} [Field F] (A : GL I F) (B : GL J F) :
    glDual (glSum (glDual A,B)) = glSum (A,glDual B) := by
  apply Units.ext
  rw [glDual_val,← map_inv,Prod.inv_mk,glSum_val,glSum_val,glDual_val]
  ext i j
  cases i <;> cases j <;> simp [← map_inv,glDual_val]

private lemma dual_prod {F : Type} [Field F] (A : GL I F) (B : GL J F) :
    glDual (glTens (A,glDual B)) = glTens (glDual A,B) := by
  apply Units.ext
  rw [glDual_val,← map_inv,Prod.inv_mk,glTens_val,glTens_val,glDual_val]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [← map_inv,glDual_val]

def column (X : Panel 2 W I) (q : ℤ) :=
  (HodgeSystem.tate 2 W 0).dual.sum (X.toHodgeSystem.tensor (HodgeSystem.tate 2 W q))

def highColumn (X : Panel 2 W I) (q : ℤ) :=
  (column X q).tensor (HodgeSystem.tate 2 W (-q)).dual

theorem read_column (X : Panel 2 W I) (q : ℤ) :
    (rowPanel X q).toHodgeSystem.SQ (column X q).dual := by
  have a : (renumberMap (shiftedDual X q) (rowNumbers I)).toMap.Mono :=
    renumber_mono _ _
  refine a.sq.trans (sq_ident (fun _ _ _ => dual_add _ _) ?_)
  intro s u
  change (((HodgeSystem.tate 2 W 0).dual.sum
    (X.toHodgeSystem.tensor (HodgeSystem.tate 2 W q))).dual.fiber s).action u =
    (((HodgeSystem.tate 2 W 0).sum
    (X.toHodgeSystem.tensor (HodgeSystem.tate 2 W q)).dual).fiber s).action u
  simp only [HodgeSystem.dual_fiber,HodgeSystem.sum_fiber,MHS.sum_action,MHS.dual_action,dual_add]

theorem read_high (X : Panel 2 W I) (q : ℤ) :
    (raised (rowPanel X q) q).toHodgeSystem.SQ (highColumn X q).dual := by
  have a : (renumberMap ((rowPanel X q).tensor (Panel.tate 2 W (-q)))
    (Equiv.prodUnique _ Unit)).toMap.Mono := renumber_mono _ _
  refine a.sq.trans (((read_column X q).tensor (.refl (HodgeSystem.tate 2 W (-q)))).trans ?_)
  refine sq_ident (fun _ _ _ => dual_prod _ _) ?_
  intro s u
  simp only [highColumn,HodgeSystem.tensor_fiber,HodgeSystem.dual_fiber,MHS.tens_action,
    MHS.dual_action,dual_prod]

#print axioms read_column
#print axioms read_high
end AbsoluteHodge.Bridge.Disk.Shore
