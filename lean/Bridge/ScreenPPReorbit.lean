module
public import Bridge.ScreenPPRevariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration
import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm
import all OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.LimitCalculus

/-! Intertwining the logarithms transports the monodromy filtration and the holomorphic gauge of the limit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open PeriodBounds.SchwarzBounds MumfordTate.Spec IteratedPeriods.Monodromy OrbitFrame
open scoped Matrix.Norms.Elementwise Topology

variable {n : Type} [DecidableEq n] [Fintype n]
    {T U : Mat n} (A : GL n ℂ) {f : ℂ → Filtration n} {F : Filtration n}

lemma switch_square (h : A.val * T = U * A.val) : A.inv * U = T * A.inv := by
  calc
    _ = A.inv * (U * A.val) * A.inv := by simp [mul_assoc]
    _ = _ := by rw [← h,← mul_assoc,A.inv_val,one_mul]

lemma switch_mw (h : A.val * T = U * A.val) (i : ℤ) :
    (mw U i).comap A.val.mulVecLin = mw T i := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mp (Limit.mw_map h i))
  intro v hv
  have r := (Limit.mw_map (switch_square A h) i) (Submodule.mem_map_of_mem hv)
  simp [mulVec_mulVec] at r
  exact r

lemma switch_extend (h : A.val * T = U * A.val) (t : IsNilpotent T) (u : IsNilpotent U)
    (e : HasLimitHodgeFiltration U (fun _ => ⊤) f 1 F) :
    HasLimitHodgeFiltration T (fun _ => ⊤) (fun z => push A.inv (f z)) 1 (push A.inv F) := by
  obtain ⟨g,hg,g₀,_,eq⟩ := e
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun u => A.inv * u * A.val
      map_add' := fun _ _ => by simp only [mul_add,add_mul]
      map_smul' := fun _ _ => by simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul] }
  refine ⟨fun q => A.inv * g q * A.val,(L.toContinuousLinearMap.analyticAt _).comp hg,
    by simp only [g₀,mul_one,A.inv_val],.of_forall fun _ _ => le_top,?_⟩
  filter_upwards [eq] with z hz
  have r : A.inv * NormedSpace.exp (z • U) = NormedSpace.exp (z • T) * A.inv := by
    apply exponential_square _ (u.smul _) (t.smul _)
    rw [Matrix.mul_smul,Matrix.smul_mul,switch_square A h]
  have hf : f z = push (NormedSpace.exp (z • U) * g (qCover 1 z)) F := funext hz
  change ∀ p, _ = push (NormedSpace.exp (z • T) * (A.inv * g (qCover 1 z) * A.val))
    (push A.inv F) p
  rw [hf,← push_mul,← mul_assoc,r,← push_mul]
  simp only [mul_assoc,A.val_inv,mul_one]
  exact fun _ => trivial

end AbsoluteHodge.Bridge.Disk
