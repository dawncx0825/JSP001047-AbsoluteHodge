module
public import Bridge.OrbitRealBertiniRows
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-! Bertini for the bilinear section through a prescribed complete
intersection. For the product application there are d horizontal
equations and one equation cutting out the two levels. -/
@[expose] public noncomputable section
set_option maxHeartbeats 800000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Scheme.Hom Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle Filter

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] {X : Scheme.{0}} {f : X ⟶ Sp 𝕜}
    [QuasiCompact f] {κ ι : Type} [Fintype ι] {D : κ → X.IdealSheafData}
    {T : ι → X.IdealSheafData} {M L : ι → X.Line} {B : X.Line}
    {t : ι → X.Raw}

def PairSection (f : X ⟶ Sp 𝕜) (D : κ → X.IdealSheafData)
    (T : ι → X.IdealSheafData) (t w : ι → X.Raw) (B : X.Line) : Prop :=
  ∃ (W : ι → X.IdealSheafData) (I : X.IdealSheafData),
    (∀ i x, (W i).stalk x = Ideal.span {w i x}) ∧
    f.SNC (Sum.elim (Sum.elim D T) W) ∧
    B.Reg (∑ i, t i * w i) ∧
    (∀ x, I.stalk x = Ideal.span {(∑ i, t i * w i) x}) ∧
    f.SNC (Option.elim · I D)

theorem paired {η : ι → Type} [∀ i, Fintype (η i)] (s : ∀ i, η i → X.Raw)
    (h : f.SNC (Sum.elim D T)) (hd : ∀ x, f.rdim x < 2 * Fintype.card ι)
    (et : ∀ i x, (T i).stalk x = Ideal.span {t i x})
    (rt : ∀ i, (M i).Reg (t i)) (e : ∀ i, M i * L i = B)
    (hs : ∀ i j, (L i).Reg (s i j)) (hj : ∀ i x, f.JetSeparatesAt x (s i)) :
    ∃ w, (∀ i, (L i).Reg (w i)) ∧ PairSection f D T t w B := by
  let a : (Σ i, η i) → X.Raw := fun u => t u.1 * s u.1 u.2
  let U : Set X := {x | ∃ i, IsUnit (t i x)}
  have ho : IsOpen U := by
    change IsOpen {x | ∃ i, IsUnit (t i x)}
    rw [Set.ofPred_exists]
    apply isOpen_iUnion
    intro i
    convert (X.unitOpen (t i)).isOpen using 1
    exact Set.ext fun x => (rt i).mem_unitOpen.symm
  have reg (u) : B.Reg (a u) := by
    rw [← e u.1]
    exact (rt u.1).mul (hs u.1 u.2)
  have jet : ∀ x ∈ U, f.JetSeparatesAt x a := by
    rintro x ⟨i,hi⟩
    exact ((hj i x).mul_left hi).of_subfamily fun j => ⟨⟨i,j⟩,rfl⟩
  have base : f.SNC D := h.restrict (e := Sum.inl) Sum.inl_injective
  have := h.smooth
  obtain ⟨c,W,⟨I,hI,hu⟩,sn,hw⟩ := rows f s h hs hj
    (bertiniOn ho (fun x _ => base.sncAt x) (reg_zero B) reg jet)
  let w := row f s c
  have rw' (i) : (L i).Reg (w i) := f.reg_sum_spCoord (hs i) _
  have rb : B.Reg (∑ i, t i * w i) := by
    refine reg_sum fun i _ => ?_
    rw [← e i]
    exact (rt i).mul (rw' i)
  have identity : 0 + ∑ u, f.spCoord (c u) * a u = ∑ i, t i * w i := by
    rw [zero_add,Fintype.sum_sigma]
    simp only [w,row,a,Finset.mul_sum,mul_left_comm]
  rw [identity] at hI
  refine ⟨w,rw',W,I,hw,sn,rb,hI,?_⟩
  have := base.finite
  apply snc_iff.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hu x hx
  have zt (i) : ¬ IsUnit (t i x) := fun hi => hx ⟨i,hi⟩
  have he (i) := et i x
  have unit := unit_on_base sn (hd x) he (fun i => hw i x) zt
  exact (base.sncAt x).option ((fg_line rb hI).fgAt x) (hI x) (at_base h he zt unit)

end AbsoluteHodge.Bridge.Disk.Layers
