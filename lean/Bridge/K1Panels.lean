module
public import Bridge.K1Outputs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

/-- One fixed presentation, with a surjective holomorphic output. -/
structure Panel (F : ThermalInput) (X : Safe F.C.mood) (b : PairedAnnuli) where
  W : Frame F.ι
  p : Scroll F.C.mood X.bulk W
  M : ∀ i, ℂ → Matrix (X i) (W i) ℂ
  surj : ∀ i z, Surj (M i z)
  hol : ∀ i, Entries b (M i)

namespace Panel
variable (P : Panel F X b)

def value (z : F.ι → ℂ) : Ground F.C X :=
  (P.p.lat F.C).push X (fun i => P.M i (z i)) (fun i => P.surj i (z i))

def cost (i : F.ι) (z : ℂ) : ℝ :=
  (F.C.wheel i).tally ((P.p.pp i).push (P.M i z) (P.surj i z)) / X.bulk i

theorem dsh (i : F.ι) : SubharmonicLimit (P.cost i) b.shell :=
  dsh_tally ⟨F.b.t i,F.price i,F.side i⟩ (P.p.pp i) (P.surj i) (P.hol i) _ (X.bulk.pos i)

theorem limit (z : F.ι → ℂ) (x : Hall F.C X) (h : P.value z = x.val) :
    Tendsto (fun i => P.cost i (z i)) F.b.U (𝓝 (vol x)) := by
  have k : InMats F.C.mood.K (fun i => P.M i (z i)) := by
    intro i a b
    exact Subfield.mem_top _
  apply OAI.Analysis.trim_tendsto_iff.mp
  unfold value at h
  rw [← Scroll.lat_push F.C P.p X.toFrame _ _ k] at h
  exact ((Zone.liftH_vol x).trans ((congrArg vol h.symm).trans (Scroll.vol_lat F.C _))).symm

def base (b : PairedAnnuli) (p : Scroll F.C.mood X.bulk X) : Panel F X b where
  W := X
  p := p
  M _ _ := 1
  surj _ _ := .one
  hol _ := fixed _ _

lemma base_value (p : Scroll F.C.mood X.bulk X) (z : F.ι → ℂ) :
    (base (F:=F) (X:=X) b p).value z = p.lat F.C :=
  AmbientLattice.push_one _

#print axioms dsh
#print axioms limit
end Panel
end AbsoluteHodge.Bridge.K1.Grid
