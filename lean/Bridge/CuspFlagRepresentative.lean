module

public import Bridge.CuspBoundaryPrimitive
public import Bridge.CuspRelativeForms
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-! Compactly supported representatives of the *given* Hodge-filtered
relative Betti class. The defect form is independent of the shrinking
neighborhood and vanishes pointwise in the full ambient tensor space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Cell Geo Analytic Form Betti
open AlgebraicGeometry CategoryTheory Filter Topology Set
set_option maxHeartbeats 3800000
attribute [local instance] IsProjective.isProper
variable {K : Type} [Field K] [Geo.HodgeComparison] {s : K →+* ℂ} {i p : ℤ}
    {X D : SchFT K} [Smooth X.π] [Smooth D.π] [IsProjective X.π] [IsProjective D.π]
    (f : D ⟶ X) [IsClosedImmersion f.hom]
local notation "Z" => X.pt (Sp.pt s)
local notation "j" => f.an (Sp.pt s)

theorem flag_representative {x : (pair f).HB (Sp.pt s) ℂ i} (hx : x ∈ (pair f).F s i p) :
    ∃ e : Form Z, e.HasDeg (i-1) ∧ (∀ z, e.ZeroAt (j z)) ∧
      ∀ t ∈ 𝓝ˢ (range j), ∃ (a b θ : Form Z) (k l : Set Z),
        a.HasDeg i ∧ b.HasDeg i ∧ d a = 0 ∧ b.IsFil p ∧
        (relRestrictSmooth ℂ j (smoothAtAn _ f)).H i (pairB (Sp.pt s) ℂ i f x) =
          relIntegralClass j (smoothAtAn _ f) i a 0 ∧
        IsCompact k ∧ Disjoint k (range j) ∧ a.SupportedIn k ∧ b.SupportedIn k ∧
        IsCompact l ∧ l ⊆ t ∧ θ.SupportedIn l ∧
        a - b = d θ * e := by
  obtain ⟨α,β,ha,hb,fa,fb,ca,cb,integrates⟩ := pair_filtered_forms f hx
  have : CompactSpace (D.pt (Sp.pt s)) := D.π.compactSpace_an (Sp.pt s)
  have : CompactSpace (X.pt (Sp.pt s)) := X.π.compactSpace_an (Sp.pt s)
  have emb : HolEmbedding j := f.hom.holEmbedding_an f.over
  obtain ⟨γ,φ,dg,dp,fp,agree,gb,ng⟩ := boundary_primitive emb ha hb fb ca cb
  refine ⟨φ - γ,dp.sub dg,?_,?_⟩
  · intro z
    simpa only [sub_self] using (agree z).symm.sub (EqAt.refl γ (j z))
  · intro t ht
    obtain ⟨a,b,θ,k,l,da,db,cl,fl,h,supp⟩ :=
      compact_cut ha ca cb fa dg gb ng dp fp ht
    exact ⟨a,b,θ,k,l,da,db,cl,fl,integrates.trans h.symm,supp⟩

#print axioms flag_representative
end AbsoluteHodge.Bridge.Disk.Shore.Compact
