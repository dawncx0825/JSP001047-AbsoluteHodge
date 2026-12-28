module
public import Bridge.ChartTotal
public import Bridge.InfinityFiber
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())

variable (X : SchFT ℂ) (D : X.X.IdealSheafData)

theorem divisor (sn : X.π.SNC (fun _ : Unit => D)) :
    ThomPair (X.closedImm D) (X.openImm D.support.compl) 1 := by
  let i := X.closedImm D
  have eq : i.hom.ker = D := X.ker_closedImm D
  have sm := (sn.stratum_one () eq).smooth
  rw [i.over] at sm
  refine ⟨truePair_closedImm X D,sn.smooth,sm,?_⟩
  intro x
  have h := (sn.sncAt _).rdim_stratum_range (i := i.hom)
    (Function.injective_id (α := Unit)) (by simpa only [id_eq,iSup_const] using eq) (z := x)
  rw [i.over,show Nat.card Unit = 1 by simp] at h
  exact h

theorem rest (E : X.X.IdealSheafData) (sn : X.π.SNC (two D E)) :
    (X.closedSub E).π.SNC (fun _ : Unit => D.comap (X.closedImm E).hom) := by
  have h := sn.stratum_range (i := (X.closedImm E).hom)
    (e := fun _ : Unit => none) (Function.injective_of_subsingleton _)
    (Option.some_injective _) (by simp) (by rw [ker_closedImm,iSup_const];rfl)
  rw [(X.closedImm E).over] at h
  exact h

#print axioms divisor
#print axioms rest
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
