module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Horizontal
public import OAI.NumberTheory.Transcendence.Geo.Katz.LogConn
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

/-!
# Calibration of variation

On a good base, we give the actual:
* Gauss–Manin connection (Katz roof)
* de Rham frames and fiber specialization
* local Betti cohomology via disks
* charts (analytic fundamental matrices of the horizontal equation)
  from local Betti frames
* also compatibility with weight and Hodge structures in the family.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open AlgebraicGeometry CategoryTheory Polynomial

namespace Family

variable {d : ℕ} (F : Family qbar d)
variable {n : Type} [DecidableEq n] [Fintype n]


open LogSch LogFam

abbrev pt : Discrete Unit := Discrete.mk ()

abbrev proj := unitsMap (Sp.map (algebraMap qbar F.R))

abbrev diagram := (Functor.const (Discrete Unit)).obj F.space

abbrev jetOrd (w : F.proj.OneForm) :=
  jet (F.diagram ⋙ ofSFT _) F.proj w

attribute [local irreducible] CxSh.god CxSh.sectionCx

abbrev Jet (w : F.proj.OneForm) := (F.jetOrd w).obj pt

abbrev singleIso := Cell.cohSingleIso (Geo.N F.R) F.space

open Module Matrix

/-- Horizontal equation in a chosen frame, cleared of denominators. -/
def Equation (op : AddMonoid.End F.DR) (e : F.Frame n) (L : Law n) : Prop :=
  ∃ k : ℕ, L.d = F.D^(k+1) ∧
    ∀ j, (algebraMap qbar[X] F.R L.d) • op (e j) =
      ∑ l, (algebraMap qbar[X] F.R (L.N l j)) • e l

/-- Evaluation neighborhood over a complex embedding. -/
structure Probe (σ : qbar →+* ℂ) (U : Set ℂ) where
  eval : U → (F.R →+* ℂ)
  eval_spec (z : U) : Eval F.D σ z (eval z)
  probe : C(U, (Sp F.R).pt ℂ)
  probe_spec (z : U) : probe z = Sp.pt (eval z)

namespace Probe

variable {F} {σ : qbar →+* ℂ} {U : Set ℂ} (p : F.Probe σ U)

abbrev Total := F.cell.probeB p.probe ℚ d

abbrev ev (z : U) :=
  F.cell.evB ℚ d p.probe z (p.probe_spec z)

/-- Restrict a class from over U to a fiber (using the cartesian model given). -/
def res (z : U) {Y : SchFT ℂ} (c : SFT.Cart (Sp.map (p.eval z)) Y F.space) :
    p.Total →ₗ[ℚ] (Cell.single Y).HB (Sp.pt (RingHom.id ℂ)) ℚ d :=
  ((Cell.Along.singleCart c).pullB ℚ d (by simp)).comp (p.ev z)

/-- Disk stability: fiber restriction over the disk identifies
rational Betti cohomology (with weight filtration) on the fibers. -/
structure Stable : Prop where
  ev (z : U) : Function.Bijective (p.ev z)
  res (z : U) {Y : SchFT ℂ} (c : SFT.Cart (Sp.map (p.eval z)) Y F.space) :
    Function.Bijective (p.res z c)
  weight (w : ℤ) : ∃ V : Submodule ℚ p.Total,
    ∀ (z : U) {Y : SchFT ℂ} (c : SFT.Cart (Sp.map (p.eval z)) Y F.space) x,
      p.res z c x ∈ (Cell.single Y).W (RingHom.id _) ℚ d w ↔ x ∈ V

/-- The period matrices over U actual charts solving the equation. -/
def Charts (e : F.Frame n) (P : Pack n) (L : Law n) : Prop :=
  Nonempty (Basis n ℚ p.Total) ∧
    ∀ (b : Basis n ℚ p.Total),
      ∃ f : ℂ → GL n ℂ,
        (∀ z : U, L.Chart P σ z f) ∧
        ∀ (z : U) {Y : SchFT ℂ} (c : SFT.Cart (Sp.map (p.eval z)) Y F.space),
          ∃ r : (Cell.single Y).Frames (RingHom.id _) d n,
            (∀ i, F.spD c (e i) = r.d i) ∧
            (∀ i, p.res z c (b i) = r.b i) ∧
            (f z).val = (2 * Real.pi * Complex.I)^d • r.period.val

end Probe

/-- Untwisted Hodge filtration; in algebraic form, as subbundles.
The connection satisfies Griffiths transversality. -/
def HasFiltration (op : AddMonoid.End F.DR) : Prop :=
  ∃ V : ℤ → Submodule F.R F.DR,
    Antitone V ∧ (∃ p, V p = ⊤) ∧ (∃ p, V p = ⊥) ∧
    (∀ p, ∃ W, IsCompl (V p) W) ∧
    (∀ (p : ℤ) (ρ : F.R →+* ℂ) (Y : SchFT ℂ) (c : SFT.Cart (Sp.map ρ) Y F.space),
      (Cell.single Y).FD d p = Submodule.span ℂ ((F.spD c) '' (V p : Set _))) ∧
    ∀ p, ∀ x ∈ V p, op x ∈ V (p - 1)

end Family

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
