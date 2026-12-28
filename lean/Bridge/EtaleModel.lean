module
public import Bridge.EtaleArch
public import Bridge.EtaleSmall
public import Bridge.QPSmall
public import EtaleBridge.Artin

/-! A single small étale complex for all embeddings of the same field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.EtaleArch
open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate (QP)

theorem cover (k : Type) [Field k] :
    ∃ I : Type, Nonempty (SmallModel.Cover (QP k)ᵒᵖ I) := by
  obtain ⟨I,Z,hZ⟩ := qp_small k
  choose r hr using hZ
  refine ⟨I, ⟨⟨fun a => op (Z a), fun X => r X.unop,
    fun X => (hr X.unop).some.symm.op, ?_⟩⟩⟩
  intro a b
  exact small_of_injective (f := fun u : op (Z a) ⟶ op (Z b) => (qpToSFT k).map u.unop)
    (fun _ _ h => Quiver.Hom.unop_inj ((qpToSFT k).map_injective h))

structure Model (k : Type) [Field k] (n : ℕ) where
  G : (QP k)ᵒᵖ ⥤ Cx.{0}
  u : Cx.NatX G (source k (ZMod n))
  qi : u.Qiso
  mono (X i) : Function.Injective ((u.app X).f i)

variable {k : Type} [Field k] {n : ℕ}

theorem Model.ge (M : Model k n) (X : QP k) : (M.G.obj (op X)).IsGE 0 := by
  intro i hi
  have : Subsingleton (((source k (ZMod n)).obj (op X)).E i) :=
    (Et.coeff_isGE (ZMod n) (asSFT X).X).Rsections i hi
  exact (M.mono (op X) i).subsingleton

theorem exists_model [IsAlgClosed k] (σ : k →+* ℂ) (n : ℕ) [NeZero n] :
    Nonempty (Model k n) := by
  let : ArtinKit := ArtinKit.assembled
  obtain ⟨I,⟨P⟩⟩ := cover k
  let : ∀ X i, Small.{0} (((source k (ZMod n)).obj X).H i) :=
    fun X i => small_of_injective (comparison_qiso σ n X i).injective
  obtain ⟨G,u,h,m⟩ := SmallModel.replacement P (source k (ZMod n))
  exact ⟨G,u,h,m⟩

end AbsoluteHodge.Bridge.EtaleArch
