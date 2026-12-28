module
public import Bridge.SharpNode
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti MumfordTate.M.Pencil Milnor Curves Plane VanPacket
open Path.Homotopic.Quotient
set_option maxHeartbeats 850000
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (G : VanPacket X B) (n : ℤ) {a b c : G.good}

abbrev coreAt (a : G.good) := LinearMap.ker (πH ℚ (subVal (G.Y a)) n)

def coreTr (q : πpath a b) : coreAt G n a ≃ₗ[ℚ] coreAt G n b where
  toFun x := ⟨G.tr ℚ n q x.val,(G.π_tr ℚ n q x.val).trans x.property⟩
  invFun y := ⟨G.tr ℚ n q.symm y.val,(G.π_tr ℚ n q.symm y.val).trans y.property⟩
  left_inv x := Subtype.ext (show G.tr ℚ n q.symm (G.tr ℚ n q x.val) = x.val by simp)
  right_inv y := Subtype.ext (show G.tr ℚ n q (G.tr ℚ n q.symm y.val) = y.val by simp)
  map_add' x y := Subtype.ext (map_add (G.tr ℚ n q) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (G.tr ℚ n q) r x.val)

theorem core_apply (q : πpath a b) (x : coreAt G n a) :
    (coreTr G n q x).val = G.tr ℚ n q x.val := rfl

theorem core_trans (q : πpath a b) (r : πpath b c) (x : coreAt G n a) :
    coreTr G n (q.trans r) x = coreTr G n r (coreTr G n q x) :=
  Subtype.ext (G.tr_trans_apply ℚ n q r x.val)

#print axioms coreTr
#print axioms core_trans
end AbsoluteHodge.Bridge.Affine.Pencil
