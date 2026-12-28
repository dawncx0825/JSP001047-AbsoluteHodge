module
public import Bridge.K1RootTangent
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

/-- Entrywise regularity on an annulus, including continuity up to the rims. -/
structure Regular (b : PairedAnnuli) (f : ℂ → ℂ) : Prop where
  c : ContinuousOn f b.shell
  d : DifferentiableOn ℂ f (interior b.shell)

lemma constant (b : PairedAnnuli) (a : ℂ) : Regular b (fun _ => a) :=
  ⟨continuousOn_const,differentiableOn_const _⟩

lemma Regular.mul {f g : ℂ → ℂ} (hf : Regular b f) (hg : Regular b g) :
    Regular b (fun z => f z * g z) := ⟨hf.c.mul hg.c,hf.d.mul hg.d⟩

lemma sum_reg {J : Type} [Fintype J] {f : J → ℂ → ℂ} (h : ∀ j, Regular b (f j)) :
    Regular b (fun z => ∑ j, f j z) :=
  ⟨continuousOn_finsetSum _ fun j _ => (h j).c,by
    have hd := fun j => (h j).d
    fun_prop⟩

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]

def Entries (b : PairedAnnuli) (M : ℂ → Matrix Y W ℂ) : Prop :=
  ∀ i j, Regular b (fun z => M z i j)

omit [Fintype Y] [Fintype W] in
lemma fixed (b : PairedAnnuli) (M : Matrix Y W ℂ) : Entries b (fun _ => M) :=
  fun _ _ => constant b _

omit [Fintype Y] [Fintype Z] in
lemma Entries.mul {M : ℂ → Matrix Y W ℂ} {N : ℂ → Matrix W Z ℂ}
    (h : Entries b M) (k : Entries b N) : Entries b (fun z => M z * N z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum_reg (f:=fun w z => M z i w * N z w j) (fun w => (h i w).mul (k w j))

omit [Fintype Y] [Fintype W] [Fintype Z] in
lemma Entries.block {M : ℂ → Matrix Y Y ℂ} {N : ℂ → Matrix W Z ℂ}
    (h : Entries b M) (k : Entries b N) : Entries b (fun z => fromBlocks (M z) 0 0 (N z)) := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact constant b 0
  · exact constant b 0
  · exact k i j

omit [Fintype Y] in
lemma same_cond (p : PP W) (M : Matrix Y W ℂ) (h : Surj M) :
    (p.push M h).cond = p.cond := by
  classical
  unfold PP.cond PP.push Gen.rows Gen.push
  congr 1
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem dsh_tally (o : VolumeData) (p : PP W) {M : ℂ → Matrix Y W ℂ}
    (hs : ∀ z, Surj (M z)) (hm : Entries b M) (a : ℝ) (ha : 0 < a) :
    SubharmonicLimit (fun z => (Wheel.arch o).tally (p.push (M z) (hs z)) / a) b.shell := by
  classical
  have mat : Entries b (fun z => fromBlocks (1 : Matrix p.K p.K ℂ) 0 0 (M z) * p.gen.mat) :=
    ((fixed b (1 : Matrix p.K p.K ℂ)).block hm).mul (fixed b p.gen.mat)
  have vol := Gen.dsh_vol o p.gen.portLayout
    (X:=p.K ⊕ Y) (M:=fun z => fromBlocks (1 : Matrix p.K p.K ℂ) 0 0 (M z) * p.gen.mat) (fun z => (p.push (M z) (hs z)).gen.surj)
    (fun i j => (mat i j).c) (fun i j => (mat i j).d)
  simp only [Wheel.tally,same_cond,div_eq_inv_mul,sub_eq_add_neg]
  exact ((vol.nonneg_mul (Nat.cast_nonneg (Fintype.card (p.K ⊕ Y)))).add (.const (-(Wheel.arch o).total p.cond))).nonneg_mul (inv_nonneg.mpr ha.le)

#print axioms dsh_tally
end AbsoluteHodge.Bridge.K1.Grid
