module
public import Bridge.K1Panels

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

lemma Entries.blocks {A B C D : Type} {M : ℂ → Matrix A B ℂ} {N : ℂ → Matrix C D ℂ}
    (h : Entries b M) (k : Entries b N) : Entries b (fun z => fromBlocks (M z) 0 0 (N z)) := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact constant b 0
  · exact constant b 0
  · exact k i j

namespace Panel
variable (P Q : Panel F X b)

def glue : Panel F X b where
  W := P.W.sum Q.W
  p := P.p.sum Q.p
  M i z := fromCols (1 : Matrix (X i) (X i) ℂ) 1 *
    fromBlocks (P.M i z) 0 0 (Q.M i z)
  surj i z := (Surj.codiag _).mul ((P.surj i z).blocks (Q.surj i z))
  hol i := (fixed b _).mul ((P.hol i).blocks (Q.hol i))

lemma glue_value (z : F.ι → ℂ) :
    (P.glue Q).value z = P.value z ⊔ Q.value z := by
  erw [← AmbientLattice.merge_one,AmbientLattice.merge]
  unfold value
  erw [AmbientLattice.sum_push,AmbientLattice.push_push,← Scroll.lat_sum]
  rfl

variable (N : ∀ i, ℂ → Matrix (X i) (X i) ℂ) (hs : ∀ i z, Surj (N i z))
    (hc : ∀ i, Entries b (N i))

def post : Panel F X b where
  W := P.W
  p := P.p
  M i z := N i z * P.M i z
  surj i z := (hs i z).mul (P.surj i z)
  hol i := (hc i).mul (P.hol i)

lemma post_value (z : F.ι → ℂ) :
    (P.post N hs hc).value z = (P.value z).push X (fun i => N i (z i)) (fun i => hs i (z i)) := by
  unfold value
  erw [AmbientLattice.push_push]
  rfl

variable (f : F.ι → ℂ → ℂ) (hn : ∀ i z, f i z ≠ 0) (hr : ∀ i, Regular b (f i))

def adjust : Panel F X b :=
  P.post (fun i z => f i z • (1 : Matrix (X i) (X i) ℂ))
    (fun i z => .csmul_one (hn i z)) (fun i _ _ => (hr i).mul (constant _ _))

lemma adjust_value (z : F.ι → ℂ) {a : ℝ}
    (h : Tendsto (fun i => F.b.t i * Real.log ‖f i (z i)‖) F.b.U (𝓝 a)) :
    (P.adjust f hn hr).value z = shift (P.value z) a := by
  erw [adjust,post_value]
  have hd := cap_dim (F.C.U : Filter F.ι) X.toReg
  exact AmbientLattice.push_cash (P.value z) hd (fun i => f i (z i)) (fun i => hn i (z i)) h

#print axioms glue_value
#print axioms adjust_value
end Panel
end AbsoluteHodge.Bridge.K1.Grid
