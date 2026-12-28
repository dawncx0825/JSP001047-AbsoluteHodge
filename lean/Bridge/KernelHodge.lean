module
public import Bridge.KernelArithmetic
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
set_option linter.unusedSectionVars false
namespace AbsoluteHodge.Bridge.Disk.KernelLattice
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]


variable {p : ℕ} [Fact p.Prime] {H : Hall} {X : HodgeSystem p H I} {Y : HodgeSystem p H J}
    {f : X.Map Y} (c : KernelLattice f.β K)

theorem fiber_sub (s : H.Mark) :
    (X.fiber s).IsSub (c.inc.map (algebraMap ℚ ℂ)).mulVecLin.range := by
  rw [c.mapped]
  exact (f.morph s).ker

def fiber (s : H.Mark) : MHS K :=
  (X.fiber s).comap (isRationalPoint_matrix_iff_range.mpr ⟨c.inc,rfl⟩)
    (c.inj _) (c.fiber_sub s)

theorem fiber_map (s : H.Mark) :
    (c.fiber s).IsHom (X.fiber s) (c.inc.map (algebraMap ℚ ℂ)) :=
  MHS.comap_isHom _ _ _

theorem shifts (s t : H.Mark) (e : H.loc s = H.loc t) :
    c.inc * (c.arithmetic.shift s t e).val = (X.shift s t e).val * c.inc :=
  c.preserved (e := RingHom.id ℚ) (h := Y.shift s t e) (g := X.shift s t e) (at_dock f s t e)

theorem shift_fiber (s t : H.Mark) (e : H.loc s = H.loc t) :
    (c.fiber s).IsHom (c.fiber t) ((c.arithmetic.shift s t e).val.map (algebraMap ℚ ℂ)) := by
  let i := c.inc.map (algebraMap ℚ ℂ)
  let g := (c.arithmetic.shift s t e).val.map (algebraMap ℚ ℂ)
  let G := (X.shift s t e).val.map (algebraMap ℚ ℂ)
  have eq : i * g = G * i := by
    dsimp only [i,g,G]
    rw [← Matrix.map_mul,c.shifts,Matrix.map_mul]
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  · intro k
    rintro _ ⟨v,hv,rfl⟩
    change i *ᵥ (g *ᵥ v) ∈ (X.fiber t).W k
    rw [mulVec_mulVec,eq,← mulVec_mulVec]
    exact (X.morph s t e).map_W _ ⟨_,hv,rfl⟩
  · intro k
    rintro _ ⟨v,hv,rfl⟩
    change i *ᵥ (g *ᵥ v) ∈ (X.fiber t).F k
    rw [mulVec_mulVec,eq,← mulVec_mulVec]
    exact (X.morph s t e).map_F _ ⟨_,hv,rfl⟩

def system : HodgeSystem p H K where
  toArithmeticSystem := c.arithmetic
  fiber := c.fiber
  weight s t := by
    funext k
    simp only [fiber,MHS.comap_W,X.weight s t]
  morph := c.shift_fiber

def inclusion : c.system.Map X where
  β := c.inc
  ar s t r := (c.preserved (f.ar s t r)).symm
  morph := c.fiber_map

theorem mono : c.inclusion.Mono := c.inj (RingHom.id ℚ)

theorem horiz (h : X.Horizontal) : c.system.Horizontal := h.mono c.mono

end AbsoluteHodge.Bridge.Disk.KernelLattice
