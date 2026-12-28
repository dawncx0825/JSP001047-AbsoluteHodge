module

public import Bridge.CuspBoundaryPrimitive
public import Bridge.CuspWeightForms
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-! Every class below the middle weight admits logarithmic cutoffs using
one fixed smooth form. No choice of cutoff is made in advance. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Cell Geo Analytic Form Betti
open AlgebraicGeometry CategoryTheory Filter Topology Set
set_option maxHeartbeats 2900000
attribute [local instance] IsProjective.isProper
variable {K : Type} [Field K] [Geo.Mixed] {s : K →+* ℂ} {i : ℤ}
    {X D : SchFT K} [Smooth X.π] [Smooth D.π] [IsProjective X.π] [IsProjective D.π]
    (f : D ⟶ X) [IsClosedImmersion f.hom]
local notation "Z" => X.pt (Sp.pt s)
local notation "j" => f.an (Sp.pt s)

theorem weight_representative {x : (pair f).HB (Sp.pt s) ℂ i}
    (hx : x ∈ (pair f).W s ℂ i (i-1)) :
    ∃ (γ : Form Z) (t : Set Z), γ.HasDeg (i-1) ∧ t ∈ 𝓝ˢ (range j) ∧
      ∀ θ : Form Z, θ.HasDeg 0 → θ.SupportedIn t →
        (∀ᶠ y in 𝓝ˢ (range j), θ.EqAt (1 : Form Z) y) →
      let a := -(d θ * γ)
      a.HasDeg i ∧ d a = 0 ∧
      (relRestrictSmooth ℂ j (smoothAtAn _ f)).H i (pairB (Sp.pt s) ℂ i f x) =
        relIntegralClass j (smoothAtAn _ f) i a 0 ∧
      ∃ k : Set Z, IsCompact k ∧ Disjoint k (range j) ∧ a.SupportedIn k := by
  obtain ⟨β,hb,db,integrates⟩ := pair_weight_forms f hx
  have : CompactSpace (D.pt (Sp.pt s)) := D.π.compactSpace_an (Sp.pt s)
  have : CompactSpace (X.pt (Sp.pt s)) := X.π.compactSpace_an (Sp.pt s)
  have emb : HolEmbedding j := f.hom.holEmbedding_an f.over
  have cb : res j emb.holAt 0 = d β := (map_zero _).trans db.symm
  obtain ⟨γ,φ,dg,_,_,_,gb,ng⟩ := boundary_primitive emb (hasDeg_zero i) hb
    (isFil_nonpos le_rfl β) (map_zero _) cb
  refine ⟨γ,{y | (d γ).ZeroAt y},dg,ng,?_⟩
  intro θ ht hs h1
  have eq0 : θ * d γ = θ * (0 : Form Z) := eq_on_support hs (fun _ h => h)
  have eq : -(d θ * γ) = cutForm θ 0 γ := by
    rw [cutForm,d_mul,ht.sign_eq,zpow_zero,one_smul,eq0,mul_zero,add_zero,zero_sub]
  dsimp only
  rw [eq]
  refine ⟨cut_degree (hasDeg_zero i) dg ht,cut_closed (map_zero _),
    integrates.trans (cut_relative i (map_zero _) cb gb
      (pull_one (smoothAtAn _ f) h1)).symm,?_⟩
  let v := {y : Z | (∀ᶠ z in 𝓝 y, θ.EqAt (1 : Form Z) z) ∧
    (∀ᶠ z in 𝓝 y, (d γ).ZeroAt z)}
  have vo : IsOpen v := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    exact inter_mem (eventually_eventually_nhds.mpr hy.1)
      (eventually_eventually_nhds.mpr hy.2)
  have sub : range j ⊆ v := fun y hy =>
    ⟨eventually_nhdsSet_iff_forall.mp h1 y hy,eventually_nhdsSet_iff_forall.mp ng y hy⟩
  refine ⟨vᶜ,vo.isClosed_compl.isCompact,disjoint_left.mpr (fun _ h h' => h (sub h')),?_⟩
  intro y hy
  have h : y ∈ v := not_not.mp hy
  exact (cut_vanish (φ := φ) h.2.self_of_nhds h.1).1

#print axioms weight_representative
end AbsoluteHodge.Bridge.Disk.Shore.Compact
