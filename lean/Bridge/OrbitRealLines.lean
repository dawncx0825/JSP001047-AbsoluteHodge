module
public import Bridge.OrbitRealCover
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic

/-! Mark the family of punctured lines on the actual marking cover.
The auxiliary fibers carry paths with all the original monodromies. -/
@[expose] public noncomputable section
set_option maxHeartbeats 620000
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology TopologicalSpace Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.HodgeBounds
open scoped unitInterval
variable {W : Hall} (C : Cage W)

def lineDomain : Opens (W.Mark × ℂ) :=
  ⟨{x | ∀ i ∈ C.holes, x.2 ≠ W.loc x.1 i},
   C.isOpen_region.preimage ((W.loc.continuous.comp continuous_fst).prodMk continuous_snd)⟩

def linePoint (p : lineDomain C) : C.W.Pt := C.pt (W.loc p.val.1) p.val.2 p.property

theorem linePoint_cont : Continuous (linePoint C) := by
  unfold linePoint
  exact C.continuous_pt (W.loc.continuous.comp continuous_subtype_val.fst) continuous_subtype_val.snd

def markedLines : MarkedLines W.Mark where
  dom := lineDomain C
  aux t := W.loc t C.aux
  aux_cont := (Sol.continuous_apply C.aux).comp W.loc.continuous
  aux_mem t i hi := by
    have h := ((C.clear i hi).map (W.loc t).toRingHom).ne_zero
    rw [map_sub] at h
    exact sub_ne_zero.mp h
  Y := OverMark C.W.loc (linePoint C)
  loc := overProj
  cover := overProj_cover C.W.covering (linePoint_cont C)
  surj x := by
    obtain ⟨y,hy⟩ := C.W.surjective (linePoint C x)
    exact ⟨⟨(x,y),hy⟩,rfl⟩

local notation "P" => markedLines C

def above (y : (P).Y) : C.W.Mark := y.val.2

theorem above_cont : Continuous (above C) := continuous_subtype_val.snd

theorem above_base (y : (P).Y) :
    C.baseHom.pt (C.W.loc (above C y)) = W.loc ((P).base y) :=
  (congrArg C.baseHom.pt y.property).trans (C.ptBase ..)

theorem above_w (y : (P).Y) : C.W.loc (above C y) C.w = (P).z y :=
  (congrArg (fun z : C.W.Pt => z C.w) y.property).trans (C.ptW ..)

theorem overlap {x y : (P).Y} (e : (P).co x = (P).co y) :
    C.W.loc (above C x) = C.W.loc (above C y) :=
  C.pt_ext ((above_base C x).trans ((congrArg W.loc (congrArg Prod.fst e)).trans
    (above_base C y).symm)) ((above_w C x).trans ((congrArg Prod.snd e).trans
    (above_w C y).symm))

theorem gate_loc (x : W.Mark) : C.W.loc (C.gate.lift x) = C.originHom.pt (W.loc x) := by
  rw [C.gate.loc_lift,C.gate_toHom]

theorem aux_loc {x : (P).Y} (hx : x ∈ (P).landing) :
    C.W.loc (C.gate.lift ((P).base x)) = C.W.loc (above C x) := by
  rw [gate_loc]
  apply C.pt_ext
  · rw [above_base]
    change (C.baseHom.comp C.originHom).pt _ = _
    rw [C.retract]
    rfl
  · rw [above_w]
    change W.loc ((P).base x) (C.originHom.ψ C.w) = _
    rw [C.originHom_w]
    exact hx.symm

def upLine (x : W.Mark) (u : C.W.Mark) (h : C.baseHom.pt (C.W.loc u) = W.loc x) :
    (P).Y := by
  have hc : (x,C.W.loc u C.w) ∈ lineDomain C := by
    intro i hi
    change C.W.loc u C.w ≠ W.loc x i
    rw [← h]
    exact C.pt_clear _ i hi
  exact ⟨(⟨(x,C.W.loc u C.w),hc⟩,u),C.pt_ext (h.trans (C.ptBase ..).symm) (C.ptW ..).symm⟩

theorem above_path {y : (P).Y} {u : C.W.Mark} (e : C.W.loc u = C.W.loc (above C y))
    (γ : Path (above C y) u)
    (h : ∀ t, C.baseHom.pt (C.W.loc (γ t)) = C.baseHom.pt (C.W.loc (above C y))) :
    ∃ z : (P).Y, (P).co z = (P).co y ∧ above C z = u ∧ JoinedIn ((P).fiber ((P).base y)) y z := by
  let q := fun t => upLine C ((P).base y) (γ t) ((h t).trans (above_base C y))
  have hc : Continuous q := by
    have hl := (Sol.continuous_apply (show C.W.A from C.w)).comp (C.W.loc.continuous.comp γ.continuous)
    exact ((continuous_const.prodMk hl).subtype_mk _ |>.prodMk γ.continuous).subtype_mk _
  have hz : q 0 = y := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) γ.source
    change C.W.loc (γ 0) C.w = (P).z y
    rw [γ.source,above_w]
  refine ⟨q 1,Prod.ext rfl ?_,γ.target,⟨⟨⟨q,hc⟩,hz,rfl⟩,fun _ => rfl⟩⟩
  change C.W.loc (γ 1) C.w = (P).z y
  rw [γ.target,e,above_w]

end AbsoluteHodge.Bridge.Disk
