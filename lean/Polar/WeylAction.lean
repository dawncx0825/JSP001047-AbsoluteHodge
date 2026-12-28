module

public import Polar.Rescale
public import Polar.Harmonic

/-! An action on cohomology preserving the grading and scaling the Lefschetz
operator commutes in middle degree with the Weyl correction. Extend it to
all forms by first projecting to harmonic representatives. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module

variable {X : Type} [TopologicalSpace X] {C : Scene X} (g : Kahler C) [CompactSpace X]

private theorem rep_proj (x : C.dR) :
    g.rep (C.dR.cl _ (g.pkg.dR.cycle x)) = g.pkg.p x :=
  g.rep_unique ((g.pkg.harmonic _).mpr (g.pkg.dR.idem x))

/-- The class of the harmonic component, defined also on nonclosed forms. -/
def harmonicClass : C.dR →ₗ[ℂ] C.dR.H where
  toFun x := C.dR.cl _ (g.pkg.dR.cycle x)
  map_add' x y := by
    apply g.rep_injective
    rw [rep_proj, map_add, map_add, rep_proj, rep_proj]
  map_smul' a x := by
    apply g.rep_injective
    rw [g.rep_linear, rep_proj, rep_proj, map_smul]
    rfl

theorem rep_harmonicClass (x : C.dR) : g.rep (harmonicClass g x) = g.pkg.p x :=
  rep_proj g x

theorem harmonicClass_rep (x : C.dR.H) : harmonicClass g (g.rep x) = x :=
  g.rep_injective ((rep_harmonicClass g _).trans ((g.pkg.harmonic _).mp (g.harmonic_rep x)))

theorem harmonicClass_L (x : C.dR) :
    harmonicClass g (g.L x) = g.LHom.H (harmonicClass g x) := by
  apply g.rep_injective
  rw [rep_harmonicClass, g.rep_L, rep_harmonicClass, g.pkg.p_L]

def harmonicExtension (A : End ℂ C.dR.H) : End ℂ C.dR :=
  g.rep_linear.map ∘ₗ A ∘ₗ harmonicClass g

theorem harmonicExtension_rep (A : End ℂ C.dR.H) (u : C.dR.H) :
    harmonicExtension g A (g.rep u) = g.rep (A u) := by
  change g.rep (A (harmonicClass g (g.rep u))) = _
  rw [harmonicClass_rep]

variable {A : End ℂ C.dR.H} {a : ℂ}

theorem harmonicExtension_graded (hA : C.dR.H.Graded C.dR.H A) :
    C.dR.Graded C.dR (harmonicExtension g A) := by
  intro k x hx
  change C.dR.Deg k (g.rep (A (harmonicClass g x)))
  apply g.deg_rep_iff.mpr
  apply hA
  rw [← g.deg_rep_iff, rep_harmonicClass]
  exact g.pkg.dR.graded hx

theorem harmonicExtension_L (h : ∀ x, A (g.LHom.H x) = a • g.LHom.H (A x))
    (x : C.dR) :
    harmonicExtension g A (g.L x) = a • g.L (harmonicExtension g A x) := by
  change g.rep (A (harmonicClass g (g.L x))) = a • g.L (g.rep (A (harmonicClass g x)))
  rw [harmonicClass_L, h, g.rep_linear, g.rep_L]
  rfl

theorem harmonicWeyl_comm_middle {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)
    (hA : C.dR.H.Graded C.dR.H A)
    (ha : a ≠ 0) (h : ∀ x, A (g.LHom.H x) = a • g.LHom.H (A x))
    {x : C.dR.H} (hx : C.dR.H.Deg d x) :
    A (harmonicWeyl g hd x) = harmonicWeyl g hd (A x) := by
  apply g.rep_injective
  rw [← harmonicExtension_rep g A, rep_harmonicWeyl, rep_harmonicWeyl,
    ← harmonicExtension_rep g A]
  exact weyl_comm_middle C.dR (harmonicExtension_graded g hA)
    (fun _ _ hy => g.deg_L hy) ha (harmonicExtension_L g h)
    g.triple (fun _ _ hy => level_of_degree g hd hy) (g.deg_rep_iff.mpr hx)

end AbsoluteHodge.Polar
