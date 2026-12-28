module
public import Bridge.ChartValue
public import Bridge.SharpCone
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc PeriodBounds.MarkedSystems IteratedPeriods PeriodBounds.GeometricFamilies
variable {W : Hall} {M : AffineCompactification W.A}
    {L : (ambient M).X.Line} {d : Option ι → (ambient M).X.Raw}
    (S : System (ambient M) L d) (b : Y.X ⟶ (ambient M).X)
    (hb : ∀ z, IsUnit (d none (b z)))
    (j : Y.ratPt → (ambient M).pt (W.seat W.a))
    (ej : ∀ x, (j x).val = b.pt x.val) (em : IsOpenEmbedding j)
local notation "R₁" => perturb S b hb
local notation "T₁" => cone W M d

set_option maxRecDepth 6000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {F : cone W M d → Space ι} (pr : ∀ t, F t = t.val.2)

include em ej pr in
theorem graph (v : ι → ℂ) :
    ∃ l : Y.ratPt → PB F v, IsOpenEmbedding l ∧
      (∀ x, proj F v (l x) = value (R₁) v x) ∧
      ∀ p, p ∈ range l ↔ p.val.1.val.1 ∈ range j := by
  let u := value (R₁) v
  have cu : Continuous u := value_cont _ _
  have on (x : Y.ratPt) : sectionValue (W := W) (ambient M) d (v,u x) (j x).val = 0 := by
    rw [ej]
    exact (solves S b hb v x _).mpr rfl
  let a : Y.ratPt → T₁ := fun x => ⟨(j x,(v,u x)),on x⟩
  have ca : Continuous a := (em.continuous.prodMk ((continuous_const (y := v)).prodMk cu)).subtype_mk on
  let l : Y.ratPt → PB F v := fun x => ⟨(a x,u x),pr (a x)⟩
  have cl : Continuous l := continuous_induced_rng.mpr (ca.prodMk cu)
  let f : PB F v → (ambient M).pt (W.seat W.a) := fun p => p.val.1.val.1
  have cf : Continuous f := by
    exact (show Continuous (Subtype.val : PB F v → T₁ × ℂ) from continuous_subtype_val).fst.subtype_val.fst
  have e : range l = f ⁻¹' range j := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    change f p ∈ range j → p ∈ range l
    rintro ⟨x,hx⟩
    have t : p.val.1.val.2 = (v,p.val.2) := (pr p.val.1).symm.trans p.property
    have h := p.val.1.property
    change sectionValue (W := W) (ambient M) d p.val.1.val.2 (f p).val = 0 at h
    rw [t,← hx,ej] at h
    have eq : p.val.2 = u x := (solves S b hb v x _).mp h
    exact ⟨x,Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hx
      ((congrArg (Prod.mk v) eq.symm).trans t.symm))) eq.symm)⟩
  exact ⟨l,⟨IsEmbedding.of_comp cl cf em.isEmbedding,by rw [e];exact em.isOpen_range.preimage cf⟩,fun _ => rfl,fun p => Set.ext_iff.mp e p⟩

#print axioms graph
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
