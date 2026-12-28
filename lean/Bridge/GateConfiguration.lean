module
public import Bridge.GatePattern
@[expose] public noncomputable section
set_option maxHeartbeats 320000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle

open PeriodBounds.MarkedSystems
variable {R B : Type} [CommRing R] [CommRing B] {a : ℕ}
variable (M : AffineCompactification R) (φ : R →+* B)
local notation "N₁" => M.baseChange φ
local notation "h₁" => cylinderMap M φ

structure Configuration (M : AffineCompactification R) (a : ℕ)
    (g : (ambient M).X.Raw) where
  I : (ambient M).X.IdealSheafData
  T : Fin a → M.bar.X.IdealSheafData
  W : Option (Fin a) → (ambient M).X.IdealSheafData
  st : ∀ x, I.stalk x = Ideal.span {g x}
  ok : (ambient M).π.SNC (Option.elim · I (boundary M))
  sn : (ambient M).π.SNC (pattern M T W)
  af : ∀ i, IsAffineOpen (T i).support.compl
  aw : ∀ i, IsAffineOpen (W i).support.compl
  van : contains M T W g

theorem configure {g : (ambient M).X.Raw} {I : (ambient M).X.IdealSheafData}
    {T : Fin a → M.bar.X.IdealSheafData} {W : Option (Fin a) → (ambient M).X.IdealSheafData}
    (st : ∀ x, I.stalk x = Ideal.span {g x})
    (ok : (ambient (N₁)).π.SNC (fun i => (Option.elim i I (boundary M)).comap (h₁)))
    (sn : (ambient (N₁)).π.SNC (fun i => (pattern M T W i).comap (h₁)))
    (af : ∀ i, IsAffineOpen (T i).support.compl)
    (aw : ∀ i, IsAffineOpen (W i).support.compl) (van : contains M T W g) :
    Nonempty (Configuration (N₁) a ((h₁).rawMap g)) := by
  let p := (M.bar.cart (Sp.map φ)).hom
  have : IsAffineHom p :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (M.bar.cart (Sp.map φ)).pb.flip inferInstance
  have : IsAffineHom (h₁) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (cylinder_square M φ).flip inferInstance
  refine ⟨⟨I.comap (h₁),fun i => (T i).comap p,fun i => (W i).comap (h₁),
    stalk_section _ st,?_,?_,?_,?_,?_⟩⟩
  · have eq : (fun i => (Option.elim i I (boundary M)).comap (h₁)) =
        (fun i => Option.elim i (I.comap (h₁)) (boundary (N₁))) := by
      funext i
      cases i with
      | none => rfl
      | some i => exact boundary_comap M φ i
    rw [eq] at ok
    exact ok
  · have eq : (fun i => (pattern M T W i).comap (h₁)) =
        pattern (N₁) (fun i => (T i).comap p) (fun i => (W i).comap (h₁)) := by
      funext i
      rcases i with (i|i)|i
      · exact boundary_comap M φ i
      · simp only [pattern,Sum.elim_inl,Sum.elim_inr]
        exact pull_levels φ M T i
      · rfl
    rw [eq] at sn
    exact sn
  · intro i
    rw [support_comap];exact (af i).preimage _
  · intro i
    rw [support_comap];exact (aw i).preimage _
  · intro Z z hz
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap]
    apply van
    intro i
    rw [ker_comp,le_map_iff_comap_le,le_map_iff_comap_le]
    have hi := hz i
    unfold p at hi
    change levels (N₁) (fun j => (T j).comap (M.bar.cart (Sp.map φ)).hom) i ≤ z.ker ∨ _ at hi
    rw [← pull_levels φ M T i] at hi
    exact hi

variable {M}
def Configuration.pull {g : (ambient M).X.Raw} (A : Configuration M a g) :
    Configuration (N₁) a ((h₁).rawMap g) :=
  (configure M φ A.st (A.ok.baseChange (cylinder_square M φ))
    (A.sn.baseChange (cylinder_square M φ)) A.af A.aw A.van).some

#print axioms configure
#print axioms Configuration.pull
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
