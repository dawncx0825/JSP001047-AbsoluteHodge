module
public import Bridge.SharpFiber
/- Adapted from OpenAI/math, Apache-2.0, see OpenAI-Apache-2.0.txt.
   lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
   revision 0364b3e06d1c3b91010358658966a9ae79491f15
   Changes: separate extension and Morse detection from acyclicity.
   Work in one degree and keep the fiber and transport explicit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti MumfordTate.M.Pencil Milnor Curves Plane VanPacket
open scoped unitInterval
set_option maxHeartbeats 1900000
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {a b : F.good} {n : ℤ} {U V : Set ℂ}

namespace LocalPencil
variable {d : ℕ} {N : Set (F.PB s)} (p : LocalPencil F s d N)
include p

theorem sharp_core (live : p.Live) (one : OneFiber F s d) (a : F.good) :
    SharpVariation (coreTr F d (a := a) (b := a)) := by
  by_cases ne : N.Nonempty
  swap
  · exact ⟨.refl a, ⟨0, fun x _ => Subtype.ext (by rw [core_apply]; simp)⟩, fun x _ =>
      p.separates live one x fun z hz => (ne ⟨_,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨D,hD,h⟩ := p.node hz d
  obtain ⟨ε,m,_,_,k,hk⟩ := h D subset_rfl hD
  suffices near : SharpVariation (coreTr F d (a := m.base) (b := m.base)) by
    let q : πpath a m.base := .mk (p.joined.joined a m.base).some
    exact near.transport _ (coreTr F d q)
      fun g => ⟨(q.trans g).trans q.symm, fun x => Subtype.ext (by simp only [core_apply]; simp)⟩
  refine ⟨m.loop, ⟨k.comp (coreAt F d m.base).subtype,fun x h =>
    Subtype.ext (hk x.val h).2⟩, fun x hx => p.separates live one x ?_⟩
  intro y hy δ n q
  obtain ⟨l,r,hr,ok⟩ := p.links y z hy hz
  obtain ⟨g,hg⟩ := n.conjugate m l r hr ok
  apply (F.tr ℚ d g).injective
  rw [← tr_trans_apply, ← hg, tr_trans_apply, ← tr_trans_apply F ℚ _ q g]
  exact congrArg Subtype.val (hx (q.trans g))

#print axioms sharp_core
end LocalPencil
end AbsoluteHodge.Bridge.Affine.Pencil
