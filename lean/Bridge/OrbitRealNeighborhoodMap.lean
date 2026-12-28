module
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinType
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Simultaneous tautness for a finite-dimensional space of classes. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Topology Set
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Tautness] {i : ℤ} {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem shrink_zero {a : C(Y,X)} (hx : BettiRegular X) (hy : BettiRegular Y)
    (ha : IsEmbedding a) {x : cohom ℚ X i} (h : pullH ℚ a i x = 0) :
    ∃ W : Set X, IsOpen W ∧ range a ⊆ W ∧ pullH ℚ (subVal W) i x = 0 := by
  obtain ⟨v,rfl⟩ := (exact_πH_pullH ℚ a i x).mp h
  obtain ⟨W,ho,t,z,rfl⟩ := lift_fromSub a hx hy ha v
  exact ⟨W,ho,t,by rw [πH_fromSub,pullH_πH]⟩

theorem shrink_all {a : C(Y,X)} (hx : BettiRegular X) (hy : BettiRegular Y)
    (ha : IsEmbedding a) (f : V →ₗ[ℚ] cohom ℚ X i) (h : ∀ v, pullH ℚ a i (f v) = 0) :
    ∃ W : Set X, IsOpen W ∧ range a ⊆ W ∧ ∀ v, pullH ℚ (subVal W) i (f v) = 0 := by
  classical
  let b := Module.finBasis ℚ V
  choose U op sub zero using fun j => shrink_zero hx hy ha (h (b j))
  let W := ⋂ j, U j
  have le (j) : W ⊆ U j := iInter_subset U j
  refine ⟨W,isOpen_iInter_of_finite op,subset_iInter sub,?_⟩
  have he : pullH ℚ (subVal W) i ∘ₗ f = 0 := by
    apply b.ext
    intro j
    change pullH ℚ (subVal W) i (f (b j)) = 0
    rw [← subVal_subIncl (le j),pullH_comp_apply,zero,map_zero]
  exact fun v => DFunLike.congr_fun he v

theorem extend_all {D : Set X} (hx : BettiRegular X) (hd : BettiRegular D)
    (f : V →ₗ[ℚ] cohom ℚ D i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : D ⊆ U, ∃ g : V →ₗ[ℚ] cohom ℚ U i,
      ∀ v, pullH ℚ (subIncl h) i (g v) = f v := by
  classical
  let b := Module.finBasis ℚ V
  choose A op sub y he using fun j => Tautness.extend hx hd (f (b j))
  let U := ⋂ j, A j
  have h : D ⊆ U := subset_iInter sub
  have le (j) : U ⊆ A j := iInter_subset A j
  let g := b.constr ℚ (fun j => pullH ℚ (subIncl (le j)) i (y j))
  have e : pullH ℚ (subIncl h) i ∘ₗ g = f := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,show g (b j) = _ from b.constr_basis ℚ _ j,
      ← pullH_comp_apply]
    exact he j
  exact ⟨U,isOpen_iInter_of_finite op,h,g,fun v => DFunLike.congr_fun e v⟩

end AbsoluteHodge.Bridge.Disk.Nearby
