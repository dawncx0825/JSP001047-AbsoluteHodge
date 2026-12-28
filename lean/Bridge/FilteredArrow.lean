module
public import Bridge.CubicalComparison
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc

/-! Factor a sheaf map through a graded subsheaf on the form-degree cutoff. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : CxSh (TopSite Y)} {B : Sheaf X}
  (f : A.Arrow (degreeSheaf B)) (s : B.Sub)
  (h : ∀ x i a, term (B.stalk x) i ((f.app x).f i a) ∈ s x)

def restrictAt (x : X) : (A.stalk (f.base x)).Hom (degree (s x).dg) where
  f i := {
    toFun a := ⟨⟨term _ i ((f.app x).f i a), h x i a⟩,
      DG.Sub.dg_deg.mpr (term_deg ((f.app x).f i a))⟩
    map_zero' := Subtype.ext (Subtype.ext (congrArg (term _ i) (map_zero ((f.app x).f i))))
    map_add' a b := Subtype.ext (Subtype.ext
      (congrArg (term _ i) (map_add ((f.app x).f i) a b))) }
  comm e a := Subtype.ext (Subtype.ext (congrArg (term _ _) ((f.app x).comm e a)))

def restrictArrow : A.Arrow (degreeSheaf s.sheaf) where
  base := f.base
  app := restrictAt f s h
  map i := Sheets.map_of_regAt fun _ _ hu =>
    degree_regAt.mpr ((s.sheaf_good).mpr (degree_regAt.mp ((f.map i).regAt hu)))

theorem restrictArrow_eq : f = (degreeHom s.ι).arrow.comp (restrictArrow f s h) :=
  CxSh.Arrow.ext (Geom.comp_id _).symm fun _ => heq_of_eq (Cx.Hom.ext fun _ _ => rfl)

variable (p : ℤ)
def restrictCut
    (hf : ∀ x i, p ≤ i → ∀ a, term (B.stalk x) i ((f.app x).f i a) ∈ s x) :
    (A.cut p).cx.Arrow (degreeSheaf s.sheaf) :=
  restrictArrow (f.comp (A.cut p).ι.arrow) s (by
    intro x i a
    change term (B.stalk x) i ((f.app x).f i a.val) ∈ s x
    by_cases hi : p ≤ i
    · exact hf x i hi _
    · have ha : (a.val : (A.stalk (f.base x)).E i) = 0 := (Cx.cut.mem _).mp a.property hi
      have hz : term (B.stalk x) i ((f.app x).f i a.val) = 0 :=
        (congrArg (term (B.stalk x) i) ((congrArg ((f.app x).f i) ha).trans
          (map_zero ((f.app x).f i)))).trans (map_zero _)
      exact hz.symm ▸ (s x).zero_mem)

theorem restrictCut_eq
    (hf : ∀ x i, p ≤ i → ∀ a, term (B.stalk x) i ((f.app x).f i a) ∈ s x) :
    f.comp (A.cut p).ι.arrow = (degreeHom s.ι).arrow.comp (restrictCut f s p hf) := by
  unfold restrictCut
  exact restrictArrow_eq _ _ _

end AbsoluteHodge.Bridge.SmoothPeriod
