module
public import Bridge.PathExtension
public import Bridge.CornerTube

/-! A relative class may be extended in the entire ambient scheme, so the
same representative can be tested at several nearby markings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1500000
attribute [local instance] AnRegular.assembled

variable {W : Hall} (M : AffineCompactification W.A)

theorem regular_over (X : SchFT W.A) : BettiRegular (X.X.pt ℂ) := by
  let : Algebra.FiniteType ℚ W.A := Algebra.FiniteType.trans (S := W.E) inferInstance inferInstance
  let p := Sp.map (algebraMap ℚ W.A)
  have : IsSFT p := (SFT.aff ℚ W.A).sft
  let s := Sp.pt (algebraMap ℚ ℂ)
  have eq (x : X.X.pt ℂ) : (X.post p).π.pt x = s :=
    (Sp.pt_toRingHom ((X.post p).π.pt x)).symm.trans (congrArg Sp.pt (Subsingleton.elim _ _))
  let e : (X.post p).pt s ≃ₜ X.X.pt ℂ :=
    ⟨⟨Subtype.val,fun x => ⟨x,eq x⟩,fun _ => rfl,fun _ => rfl⟩,
      continuous_subtype_val,continuous_id.subtype_mk _⟩
  exact ((X.post p).bettiRegular s).homeomorph e

structure Patch where
  U : Set ((ambient M).X.pt ℂ)
  op : IsOpen U
  E : Set U
  oe : IsOpen E
  y : subH ℚ E M.d

namespace Patch
variable {M} (T : Patch M) {x : W.Mark}
local notation "F" => overMark M x

structure At (x : W.Mark) : Prop where
  sub : ∀ v : (overMark M x).special, v.val.val ∈ T.U
  edge : ∀ v : (overMark M x).aside, v.val.val ∈ Subtype.val '' T.E

variable (h : T.At x)
include h

def incl : C((F).special,T.U) :=
  ⟨fun v => ⟨_,h.sub v⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem edge_mem (v : (F).aside) :
    T.incl h (subIncl (F).corner.inside v) ∈ T.E := by
  obtain ⟨y,e,eq⟩ := h.edge v
  exact (show y = T.incl h (subIncl (F).corner.inside v) from Subtype.ext eq) ▸ e

def edgeIncl : C((F).aside,T.E) :=
  ⟨fun v => ⟨_,T.edge_mem h v⟩,((T.incl h).continuous.comp
    (subIncl (F).corner.inside).continuous).subtype_mk _⟩

def rel : relCohom ℚ (subIncl (F).corner.inside) M.d :=
  relPullH ℚ _ _ (T.incl h) (T.edgeIncl h) rfl M.d T.y

def read : subH ℚ (F).bdry M.d := (F).corner.read ℚ M.d (T.rel h)

def zero : C((F).X.pt (F).s,T.U) := (T.incl h).comp (F).corner.point
def mark : C((F).bdry,T.E) := (T.edgeIncl h).comp (F).corner.mark

theorem read_eq :
    T.read h = relPullH ℚ _ _ (T.zero h) (T.mark h) rfl M.d T.y := by
  exact relPullH_comp_apply ℚ _ _ (F).corner.point (F).corner.mark rfl _
    (T.incl h) (T.edgeIncl h) rfl T.y

theorem absolute :
    pullH ℚ (T.incl h) M.d (πH ℚ (subVal T.E) M.d T.y) = (F).central ℚ M.d (T.read h) := by
  have e : (F).uncut ℚ M.d (T.read h) = T.rel h :=
    (LinearEquiv.ofBijective _ ((F).corner_bijective ℚ M.d)).symm_apply_apply _
  change _ = πH ℚ _ _ ((F).uncut ℚ M.d (T.read h))
  rw [e]
  exact (πH_relPullH ℚ _ _ (T.incl h) (T.edgeIncl h) rfl T.y).symm

end Patch

theorem patch_at (x : W.Mark) (u : subH ℚ (overMark M x).bdry M.d) :
    ∃ (T : Patch M) (h : T.At x), T.read h = u := by
  let F := overMark M x
  let f : C(F.special,F.total.X.pt ℂ) := ⟨fun z => z.val.val,
    continuous_subtype_val.comp continuous_subtype_val⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp .subtypeVal
  have ha : IsEmbedding (subIncl F.corner.inside) :=
    (IsEmbedding.of_comp_iff (g := Subtype.val) .subtypeVal).mp .subtypeVal
  obtain ⟨U,op,v,ev,E,oe,g,eg,y,hy⟩ := extend_pair
    (F.closed_regular F.away.isOpen.isClosed_compl)
    (F.closed_regular F.bigOpen.isOpen.isClosed_compl) (regular_over (W := W) F.total)
    ha hf (F.uncut ℚ M.d u)
  let T : Patch M := ⟨U,op,E,oe,y⟩
  have h : T.At x := by
    constructor
    · intro z
      exact (show (v z).val = z.val.val from DFunLike.congr_fun ev z) ▸ (v z).property
    · intro z
      exact ⟨(g z).val,(g z).property,(congrArg Subtype.val (DFunLike.congr_fun eg z).symm).trans
        (DFunLike.congr_fun ev (subIncl F.corner.inside z))⟩
  have eq : T.incl h = v := ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun ev z).symm
  have r : T.rel h = F.uncut ℚ M.d u := by
    subst v
    have e : T.edgeIncl h = g := ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun eg z)
    subst g
    exact hy
  refine ⟨T,h,?_⟩
  unfold Patch.read
  rw [r]
  exact (LinearEquiv.ofBijective _ (F.corner_bijective ℚ M.d)).apply_symm_apply _

#print axioms regular_over
#print axioms patch_at
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
