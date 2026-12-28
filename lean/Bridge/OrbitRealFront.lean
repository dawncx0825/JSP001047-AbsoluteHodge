module
public import Bridge.OrbitRealMarkers
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Even-dimensional compactified affine, allowing dimension two.
The enlarged compactification has odd dimension 2d+1. -/
@[expose] public noncomputable section
set_option maxHeartbeats 470000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT
open OAI.NumberTheory.Transcendence MumfordTate.M

structure Front (d : ℕ) where
  X : SchFT ℚ
  U : X.X.Opens
  W : X.X.Opens
  n : ℕ
  D : Fin n → X.X.IdealSheafData
  isB : Finset (Fin n)
  projective : IsProjective X.π
  snc : X.π.SNC D
  dim (x : X.X) : X.π.rdim x = 2*d
  pos : 0 < d
  memU (x : X.X) : x ∈ U ↔ ∀ i ∈ isB, x ∉ (D i).support
  memW (x : X.X) : x ∈ W ↔ ∀ i, x ∉ (D i).support
  hyperplane :
    ∃ (ι : Type) (_ : Finite ι) (e : X.X ⟶ PSpace ι) (i : ι),
      IsClosedImmersion (prod.lift X.π e) ∧
      ∀ x, e x ∈ PSpace.chart i ↔ x ∈ U
  affine : IsAffine (X.openSub U).X
  connected : PathConnectedSpace ((X.openSub U).pt ratCx)

namespace Front

variable {d : ℕ} (F : Front d)

abbrev A := F.X.openSub F.U
abbrev T := F.X.openSub F.W
abbrev n' := Fintype.card (Fin F.n ⊕ Fin 2)
def index := Fintype.equivFin (Fin F.n ⊕ Fin 2)
def bigger : Fin F.n' → (ProjectiveLine F.X.X).IdealSheafData :=
  Sum.elim (fun i => (F.D i).comap (ProjectiveLine.π F.X.X)) (centerIdeal F.X.X) ∘ F.index.symm
def outer : Finset (Fin F.n') := by
  classical
  exact Finset.univ.filter fun i => Sum.elim (fun j => j ∈ F.isB) (fun _ => True) (F.index.symm i)

theorem bound (y : ProjectiveLine F.X.X) :
    (∀ k, y ∉ (centerIdeal F.X.X k).support) ↔
      y ∈ chart F.X.X 0 ∧ y ∈ chart F.X.X 1 := by
  constructor
  · intro h
    exact ⟨(notMem_centerIdeal_iff y (by decide : (1:Fin 2) ≠ 0)).mp (h 1),
      (notMem_centerIdeal_iff y (by decide : (0:Fin 2) ≠ 1)).mp (h 0)⟩
  · intro h k
    fin_cases k
    · exact (notMem_centerIdeal_iff y (by decide : (0:Fin 2) ≠ 1)).mpr h.2
    · exact (notMem_centerIdeal_iff y (by decide : (1:Fin 2) ≠ 0)).mpr h.1

theorem inner (y : ProjectiveLine F.X.X) : y ∈ extendOpen F.U ↔
    ∀ i ∈ F.outer, y ∉ (F.bigger i).support := by
  rw [← F.index.forall_congr_right]
  simp only [outer,Finset.mem_filter,Finset.mem_univ,true_and,bigger,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.forall,Sum.elim_inl,Sum.elim_inr,true_implies]
  simp only [Scheme.IdealSheafData.support_comap]
  rw [F.bound]
  exact and_assoc.trans (and_congr (F.memU _) Iff.rfl)

theorem whole (y : ProjectiveLine F.X.X) : y ∈ extendOpen F.W ↔
    ∀ i, y ∉ (F.bigger i).support := by
  rw [← F.index.forall_congr_right]
  simp only [bigger,Function.comp_apply,Equiv.symm_apply_apply,Sum.forall,
    Sum.elim_inl,Sum.elim_inr]
  simp only [Scheme.IdealSheafData.support_comap]
  rw [F.bound]
  exact and_assoc.trans (and_congr (F.memW _) Iff.rfl)

theorem cut :
    ∃ (ι : Type) (_ : Finite ι) (e : ProjectiveLine F.X.X ⟶ PSpace ι) (i : ι),
      IsClosedImmersion (prod.lift (ProjectiveLine.π F.X.X ≫ F.X.π) e) ∧
      ∀ x, e x ∈ PSpace.chart i ↔ x ∈ extendOpen F.U := by
  obtain ⟨ι,_,a,i,hi,he⟩ := F.hyperplane
  obtain ⟨b,hb,eq⟩ := extend_chart hi i
  have h : a ⁻¹ᵁ PSpace.chart i = F.U := TopologicalSpace.Opens.ext (Set.ext he)
  rw [h] at eq
  exact ⟨_,inferInstance,b,((i,0),1),hb,fun x => Iff.of_eq (congrArg (fun V => x ∈ V) eq)⟩

theorem fiber_affine : IsAffine ((extendX F.X).openSub (extendOpen F.U)).X := by
  have := F.affine
  have := prod_isAffine F.A (Gm ℚ)
  exact IsAffine.of_isIso (extensionIso F.X F.U).hom.hom

theorem fiber_path :
    PathConnectedSpace (((extendX F.X).openSub (extendOpen F.U)).pt ratCx) := by
  have := gm_path
  have := F.connected
  have : PathConnectedSpace ((F.A.prod (Gm ℚ)).pt ratCx) :=
    (prodPtHomeo F.A (Gm ℚ) ratCx).symm.surjective.pathConnectedSpace (Homeomorph.continuous _)
  exact ((extensionIso F.X F.U).inv.pt_bijective (s := ratCx)).surjective.pathConnectedSpace
    ((extensionIso F.X F.U).inv.an ratCx).continuous

def pad : Farm where
  X := extendX F.X
  U := extendOpen F.U
  W := extendOpen F.W
  r := 2*d
  n := F.n'
  D := F.bigger
  isB := F.outer
  projective := by
    have := F.projective
    exact IsProjective.comp (ProjectiveLine.π F.X.X) F.X.π
  snc := ((snc_centerIdeal F.X.X).comp F.snc).restrict F.index.symm.injective
  dim := by
    have := F.snc.smooth
    intro x
    change (ProjectiveLine.π F.X.X ≫ F.X.π).rdim x = 2*d+1
    rw [Scheme.Hom.rdim_comp,rdim_π,F.dim,Nat.add_comm]
  lower := by have := F.pos;omega
  memU := F.inner
  memW := F.whole
  hyperplane := F.cut
  affine := F.fiber_affine
  connected := F.fiber_path

end Front
end AbsoluteHodge.Bridge.Disk.Layers
