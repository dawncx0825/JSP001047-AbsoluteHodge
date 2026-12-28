module
public import Bridge.DyadicDescent
public import Bridge.DyadicCenter
public import Bridge.DyadicPortion

/-! The parameter used by the moving pencil is the ramified axis
t ↦ t ^ r in the polynomial line over the chosen geometric point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Betti Disk Disk.Shore Cell
open Topology Scheme.pt Polynomial Analytic
attribute [local instance] AnRegular.assembled ZigComparison.assembled ArtinKit.assembled
set_option maxHeartbeats 1100000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)
local notation "w" => A.H.seat A.H.a
namespace PencilModel

abbrev line := Sp.map (C : A.H.A →+* A.H.A[X])

instance line_sft : IsSFT A.line :=
  (SFT.aff A.H.A A.H.A[X]).sft

abbrev strip := ((total A.sweep.I).post A.line).pt (A.H.seat A.H.a)

def linePoint (t : ℂ) : A.line.An w := ⟨Sp.pt (A.Q.axis t),A.axis_fixed t⟩

def toOuter : C(A.strip,(S₀).total.pt (S₀).s) :=
  ⟨fun x => ⟨A.outer.pt x.val,A.outer_at x.val
    ((Scheme.pt.pt_comp _ _ _).symm.trans x.property)⟩,
    (A.outer.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩

def stripTube {i : ℤ} (N : Disk.Nearby.Extension (overMark M W.zero).special i) :=
  A.toOuter ⁻¹' N.U

def tubeRead {i : ℤ} (N : Disk.Nearby.Extension (overMark M W.zero).special i) :
    C(A.stripTube N,N.U) :=
  ⟨fun x => ⟨_,x.property⟩,(A.toOuter.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem central_inside {i : ℤ} (N : Disk.Nearby.Extension (overMark M W.zero).special i) :
    ∀ x, Paired.fiberIncl A.line (F₀) (A.linePoint 0) x ∈ A.stripTube N :=
  fun x => N.sub (A.central_mem x)

theorem tube_origin {i : ℤ} (N : Disk.Nearby.Extension (overMark M W.zero).special i) :
    (A.tubeRead N).comp (Paired.localIncl A.line (F₀) (A.linePoint 0) (A.central_inside N)) =
      (subIncl N.sub).comp A.toSpecial := rfl

variable {L : Type} [CommRing L] [Algebra A.H.A[X] L] [Algebra.Etale A.H.A[X] L]
    {R : Type} [Ring R] {i : ℤ}
local notation "g" => Sp.map (algebraMap A.H.A[X] L)

theorem axis_compare (f : ℂ → L →+* ℂ) (hol : HolAt (fun t => Sp.pt (f t)) 0)
    (ef : ∀ᶠ t in 𝓝 0, (f t).comp (algebraMap A.H.A[X] L) = (Q₀).axis t)
    {U : Set A.strip} (ho : IsOpen U)
    (inside : ∀ x, Paired.fiberIncl A.line (F₀) (A.linePoint 0) x ∈ U)
    (b : ((single (F₀)).bch g).Het R i) (v : cohom R U i)
    (init : pullH R (Paired.localIncl A.line (F₀) (A.linePoint 0) inside) i v =
      singleB c₀ R i (F₀) (Paired.downstairs (s := Sp.pt (f 0)) (u := g)
        (show (g).pt (Sp.pt (f 0)) = c₀ by rw [Sp.map_pt,Sp.toRingHom_pt,ef.self_of_nhds]) b)) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∃ (e : (g).pt (Sp.pt (f t)) = Sp.pt (A.Q.axis t))
      (k : ∀ x, Paired.fiberIncl A.line (F₀) (A.linePoint t) x ∈ U),
      pullH R (Paired.localIncl A.line (F₀) (A.linePoint t) k) i v =
        singleB (Sp.pt (A.Q.axis t)) R i (F₀) (Paired.downstairs e b) := by
  have : Algebra.FiniteType A.H.A[X] L := inferInstance
  have : IsSFT g := (SFT.aff A.H.A[X] L).sft
  have := projective (M.baseChange A.F.ψ)
  have := projective_total A.sweep.I
  have := IsProjective.isProper (F₀).π
  let ok (t : ℂ) := (g).pt (Sp.pt (f t)) = Sp.pt (A.Q.axis t)
  have ev : ∀ᶠ t in 𝓝 (0:ℂ), ok t := by
    filter_upwards [ef] with t e
    unfold ok;rw [Sp.map_pt,Sp.toRingHom_pt,e]
  let y (t : ℂ) (e : ok t) : ((g) ≫ A.line).An w :=
    ⟨Sp.pt (f t),(pt_comp ..).trans ((congrArg A.line.pt e).trans (A.axis_fixed t))⟩
  let pred (z : ((g) ≫ A.line).An w) :=
    ∃ k : ∀ x, Paired.fiberIncl A.line (F₀) (Paired.dropChart g A.line z) x ∈ U,
      pullH R (Paired.localIncl A.line (F₀) (Paired.dropChart g A.line z) k) i v =
        singleB (Paired.dropChart g A.line z).val R i (F₀) (Paired.downstairs (s := z.val) rfl b)
  have rewrite_pred (z : ((g) ≫ A.line).An w) (p : A.line.An w)
      (e : (g).pt z.val = p.val) :
      pred z ↔ ∃ k : ∀ x, Paired.fiberIncl A.line (F₀) p x ∈ U,
        pullH R (Paired.localIncl A.line (F₀) p k) i v =
          singleB p.val R i (F₀) (Paired.downstairs e b) := by
    have ep : Paired.dropChart g A.line z = p := Subtype.ext e
    subst p
    rfl
  let y0 := y 0 ev.self_of_nhds
  have start : pred y0 :=
    (rewrite_pred y0 (A.linePoint 0) ev.self_of_nhds).mpr ⟨inside,init⟩
  obtain ⟨h,he⟩ := start
  have near : ∀ᶠ z in 𝓝 y0, pred z := Paired.compare_down g A.line (F₀) y0 ho h b v he
  classical
  let l (t : ℂ) := if e : ok t then y t e else y0
  have hl : Tendsto l (𝓝 0) (𝓝 y0) := by
    apply tendsto_subtype_rng.mpr
    apply hol.continuousAt.tendsto.congr'
    filter_upwards [ev] with t e
    simp [l,e,y]
  filter_upwards [ev,hl.eventually near] with t e hn
  rw [show l t = y t e from dif_pos e] at hn
  exact ⟨e,(rewrite_pred (y t e) (A.linePoint t) e).mp hn⟩

#print axioms axis_compare
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
