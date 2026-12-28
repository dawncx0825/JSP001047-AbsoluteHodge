module
public import Bridge.SharpCore
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti MumfordTate.M.Pencil Milnor Curves Plane VanPacket
open Path.Homotopic.Quotient
set_option maxHeartbeats 850000
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (G : VanPacket X B) (n : ℤ) {a b c : G.good}

theorem core_zero {S T : Set X} (i : S ⊆ T)
    (ambient : LinearMap.range (pullH ℚ (subIncl i) (n-1)) ≤
      LinearMap.range (pullH ℚ (subVal S) (n-1)))
    (x : subH ℚ S n) (hx : πH ℚ (subVal S) n x = 0)
    (e : x ∈ Set.range (subForget ℚ i n)) : x = 0 := by
  obtain ⟨y,rfl⟩ := e
  have zero : πH ℚ (subVal T) n y = 0 := by
    erw [subForget,subPull_def,πH_relPullH,pullH_id,LinearMap.id_apply] at hx
    exact hx
  obtain ⟨z,rfl⟩ := (exact_δH_πH ℚ _ (sub_add_cancel n 1) _).mp zero
  erw [subForget,subPull_def,relPullH_δH]
  exact (exact_pullH_δH ℚ _ (sub_add_cancel n 1) _).mpr
    (ambient (LinearMap.mem_range_self _ z))

variable {F : VanPacket X (B × ℂ)} {s : B}
def OneFiber (F : VanPacket X (B × ℂ)) (s : B) (n : ℤ) : Prop :=
  ∃ b, ∃ hb : F.Over s univ b,
    LinearMap.range (pullH ℚ (subIncl hb.subset) (n-1)) ≤
      LinearMap.range (pullH ℚ (subVal (F.Y b)) (n-1))

namespace LocalPencil
variable {d : ℕ} {N : Set (F.PB s)} (p : LocalPencil F s d N) {u : F.good}

theorem separates (live : p.Live) (one : OneFiber F s d) (x : coreAt F d u)
    (fixed : ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ q : πpath u m.base, F.tr ℚ d m.loop (F.tr ℚ d q x.val) = F.tr ℚ d q x.val) :
    x = 0 := by
  obtain ⟨b,hb,h⟩ := one
  let q : πpath u b := .mk (p.joined.joined u b).some
  have e := p.detect (n := d) (fun _ => live) (a := u) x.val (fun _ => fixed) b hb q
  apply (coreTr F d q).injective
  rw [map_zero]
  exact Subtype.ext (core_zero d hb.subset h (coreTr F d q x).val (coreTr F d q x).property e)

#print axioms core_zero
#print axioms separates
end LocalPencil
end AbsoluteHodge.Bridge.Affine.Pencil
