module
public import Bridge.ChartSlab
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies IteratedPeriods
set_option maxHeartbeats 1400000
variable {W : Hall} {M : AffineCompactification W.A}
    {L : (ambient M).X.Line} {d : Option ι → (ambient M).X.Raw}
local notation "X₁" => ambient M
local notation "c₁" => SFT.cart (X₁) (Sp.map W.a.toRingHom)
local notation "Z₁" => SFT.baseChange (X₁) (Sp.map W.a.toRingHom)
local notation "d₁" => fun i => Scheme.Hom.rawMap (SFT.Cart.hom (c₁)) (d i)

local notation "R₀" => MvPolynomial (Option ι) ℂ
local notation "a₀" => (MvPolynomial.C : ℂ →+* R₀)
local notation "D₀" => SFT.baseChange (Z₁) (Sp.map a₀)
local notation "P₀" => SFT.Cart.hom (SFT.cart (Z₁) (Sp.map a₀))
local notation "τ₀" => Sp.pt (RingHom.id ℂ)
local notation "T₁" => cone W M d

set_option backward.isDefEq.respectTransparency false
variable (G : VanPacket (cone W M d) (Space ι)) (pr : ∀ x, G.f x = x.val.2)
    (v : ι → ℂ)
local notation "b₃" => Scheme.Hom.rawMap (SFT.Cart.hom (c₁)) (d none)
local notation "g₃" => Scheme.Hom.linCombo (SFT.π (Z₁)) v ((d₁) ∘ some)

theorem section_equation (x : (X₁).pt (W.seat W.a)) (t : ℂ) :
    sectionValue (W := W) (X₁) d (v,t) x.val =
      (liftAmbient W M x).val.eval (g₃) + t * (liftAmbient W M x).val.eval (b₃) := by
  have h := linear_value (X₁) d W.a.toRingHom (v,t) x (liftAmbient W M x)
    (congrArg Subtype.val ((liftAmbient W M).symm_apply_apply x))
  refine h.symm.trans ?_
  rw [linearSection,Fintype.sum_option,map_add,map_mul,eval_spCoord,
    (liftAmbient W M x).property,Sp.toRingHom_pt,RingHom.id_apply,add_comm]
  rfl

include pr in
theorem include_slab {T : Type} [TopologicalSpace T] (f : C(T,(Z₁).ratPt × ℂ))
    (em : IsEmbedding f)
    (im : ∀ q, q ∈ range f ↔ q.1.val.eval (g₃) + q.2 * q.1.val.eval (b₃) = 0)
    (m : ℕ) (cof : ((line v ⁻¹' G.good)ᶜ).Finite)
    (sur : Function.Surjective (pullH ℚ (⟨fun z => (f z).1,f.continuous.fst⟩ : C(T,(Z₁).ratPt)) (m:ℤ))) :
    OneFiber G v ((m:ℤ)+1) := by
  let a := liftAmbient W M
  let k := fun p : (Z₁).ratPt × ℂ => (a.symm p.1,(v,p.2))
  have ek : IsEmbedding k := a.symm.isEmbedding.prodMap (IsEmbedding.of_comp
    (continuous_const.prodMk continuous_id) continuous_snd (Homeomorph.refl ℂ).isEmbedding)
  have h (z : T) : k (f z) ∈ T₁ := by
    change sectionValue (W := W) (X₁) d (v,(f z).2) (a.symm (f z).1).val = 0
    rw [section_equation,a.apply_symm_apply]
    exact (im _).mp ⟨z,rfl⟩
  let l : C(T,T₁) := ⟨fun z => ⟨k (f z),h z⟩,(ek.continuous.comp f.continuous).subtype_mk h⟩
  let p : C(T₁,(Z₁).ratPt) := ⟨fun z => a z.val.1,a.continuous.comp continuous_subtype_val.fst⟩
  apply fiber_from_total p l (IsEmbedding.of_comp l.continuous continuous_subtype_val (ek.comp em))
    _ m cof
  · have hs : p.comp l = (⟨fun z => (f z).1,f.continuous.fst⟩ : C(T,(Z₁).ratPt)) :=
      ContinuousMap.ext fun z => a.apply_symm_apply (f z).1
    rw [hs];exact sur
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨congrArg Prod.fst (pr _),mem_univ _⟩
    · intro hx
      have he : x.val.2 = (v,x.val.2.2) :=
        Prod.ext ((congrArg Prod.fst (pr x)).symm.trans hx.1) rfl
      have ht : sectionValue (W := W) (X₁) d (v,x.val.2.2) x.val.1.val = 0 :=
        he ▸ x.property
      obtain ⟨z,hz⟩ := (im (a x.val.1,x.val.2.2)).mpr ((section_equation (d := d) v x.val.1 x.val.2.2).symm.trans ht)
      exact ⟨z,Subtype.ext ((congrArg k hz).trans (Prod.ext (a.symm_apply_apply _) he.symm))⟩

#print axioms include_slab
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
