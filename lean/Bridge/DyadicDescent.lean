module
public import Bridge.DyadicRead

/-! Transfer the neighborhood comparison along the actual étale chart,
without changing the cohomology class on the original total space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Paired
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti Cell
set_option maxHeartbeats 830000
attribute [local instance] AnRegular.assembled ZigComparison.assembled

variable {R : Type} [Ring R] {i : ℤ}
    {S T V : Scheme.{0}} (u : S ⟶ T) (q : T ⟶ V) [IsSFT u] [IsSFT q] (Y : SFT T)
    {t : V.pt ℂ}

def dropChart (z : (u ≫ q).An t) : q.An t :=
  ⟨u.pt z.val,(Scheme.pt.pt_comp u q _).symm.trans z.property⟩

lemma drop_mem (z : ((Y.baseChange u).post (u ≫ q)).pt t) :
    (Y.π ≫ q).pt ((Y.cart u).hom.pt z.val) = t := by
  rw [← Scheme.pt.pt_comp, ← Category.assoc, (Y.cart u).over, Category.assoc]
  exact z.property

def dropSpace : C(((Y.baseChange u).post (u ≫ q)).pt t,(Y.post q).pt t) :=
  ⟨fun z => ⟨(Y.cart u).hom.pt z.val,drop_mem u q Y z⟩, ((Y.cart u).hom.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩

variable {U : Set ((Y.post q).pt t)}

def restrictOpen (U : Set ((Y.post q).pt t)) : C(dropSpace u q Y ⁻¹' U,U) :=
  ⟨fun x => ⟨_,x.property⟩,((dropSpace u q Y).continuous.comp continuous_subtype_val).subtype_mk _⟩

def fiberMap (z : (u ≫ q).An t) :
    C((Y.baseChange u).pt z.val,Y.pt (dropChart u q z).val) :=
  (Y.cart u).an rfl

theorem drop_eq (z : (u ≫ q).An t) :
    (dropSpace u q Y).comp (fiberIncl (u ≫ q) (Y.baseChange u) z) =
      (fiberIncl q Y (dropChart u q z)).comp (fiberMap u q Y z) := rfl

theorem open_eq (z : (u ≫ q).An t)
    (h : ∀ x, fiberIncl q Y (dropChart u q z) x ∈ U)
    (k : ∀ x, fiberIncl (u ≫ q) (Y.baseChange u) z x ∈ dropSpace u q Y ⁻¹' U)
    (b : ((single Y).bch u).Het R i) (v : cohom R U i) :
    pullH R (localIncl (u ≫ q) (Y.baseChange u) z k) i
      (pullH R (restrictOpen u q Y U) i v) =
        Arch.EB (Y.baseChange u).π z.val R i (chartClass b) ↔
    pullH R (localIncl q Y (dropChart u q z) h) i v =
        singleB (dropChart u q z).val R i Y (downstairs (s := z.val) rfl b) := by
  have eq : (restrictOpen u q Y U).comp (localIncl (u ≫ q) (Y.baseChange u) z k) =
      (localIncl q Y (dropChart u q z) h).comp (fiberMap u q Y z) := rfl
  rw [← pullH_comp_apply,eq,pullH_comp_apply,← chart_read (s := z.val) (t := (dropChart u q z).val) rfl b]
  exact (pullH_bijective R _ ((Y.cart u).isHomeomorph_an (s := z.val) rfl) i).injective.eq_iff

theorem compare_down [IsProper Y.π] (y : (u ≫ q).An t)
    (ho : IsOpen U) (h : ∀ x, fiberIncl q Y (dropChart u q y) x ∈ U)
    (b : ((single Y).bch u).Het R i) (v : cohom R U i)
    (e : pullH R (localIncl q Y (dropChart u q y) h) i v =
      singleB (dropChart u q y).val R i Y (downstairs (s := y.val) rfl b)) :
    ∀ᶠ z in 𝓝 y, ∃ k : ∀ x, fiberIncl q Y (dropChart u q z) x ∈ U,
      pullH R (localIncl q Y (dropChart u q z) k) i v =
        singleB (dropChart u q z).val R i Y (downstairs (s := z.val) rfl b) := by
  have : IsProper (Y.baseChange u).π :=
    MorphismProperty.of_isPullback (P := @IsProper) (Y.cart u).pb inferInstance
  have hy : ∀ x, fiberIncl (u ≫ q) (Y.baseChange u) y x ∈ dropSpace u q Y ⁻¹' U :=
    fun x => h (fiberMap u q Y y x)
  have hv := (open_eq u q Y y h hy b v).mpr e
  have near := compare_chart (u ≫ q) (Y.baseChange u) y
    (ho.preimage (dropSpace u q Y).continuous) hy (chartClass b) _ hv
  filter_upwards [near] with z hz
  obtain ⟨k,hk⟩ := hz
  have h' : ∀ x, fiberIncl q Y (dropChart u q z) x ∈ U := by
    intro x
    obtain ⟨w,rfl⟩ := ((Y.cart u).isHomeomorph_an (s := z.val) rfl).surjective x
    exact k w
  exact ⟨h',(open_eq u q Y z h' k b v).mp hk⟩

#print axioms compare_down
end AbsoluteHodge.Bridge.Disk.Shore.Paired
