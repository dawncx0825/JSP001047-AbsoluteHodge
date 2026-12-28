module
public import Bridge.PathSend
public import Bridge.PathTransport

/-! The nearby coordinates of all columns are transported by the same
nonzero scalar. The proof uses the single top relative trace for all
columns, and never chooses an orientation for the path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Walk Puiseux
set_option maxHeartbeats 1700000
attribute [local instance] AnRegular.assembled Poincare.assembled StiffGeometry.assembled

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : Marking W I (Cell.single M.U) M.d)
    (pc : PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero))))
    (v : I → Fin A.Q.rank → ℚ)
local notation "H₀" => A.Q.H
local notation "J₀" => comap Complex.im atTop

abbrev entry (x : (H₀).Mark) (j : I) :=
  coordinates M b rfl (A.route.lift x) (Pi.single j 1)

def SendsAll (x : (H₀).Mark) := ∃ c : ℚ, c ≠ 0 ∧
  ∀ j, A.Sends x (A.entry b x j) (c • v j)

variable (T : I → Patch M) (q : C(↑unitInterval,A.Q.H.Mark))

include pc in
theorem compare_path (h : ∀ j t, (T j).At (A.route.lift (q t)))
    (near : ∀ j, ∀ᶠ z in J₀, ∀ t, A.Reaches (T j).U (q t) z)
    (start : ∀ j, (T j).read (h j 0) = A.entry b (q 0) j) :
    A.SendsAll b v (q 0) ↔ A.SendsAll b v (q 1) := by
  let p := A.route.lift.comp q
  obtain ⟨c,nz,hc⟩ := proportional M b pc p 0 1
  have stop (j : I) : (T j).read (h j 1) = c • A.entry b (q 1) j :=
    (T j).carry p (h j) b hc (v := Pi.single j 1) (start j)
  constructor
  · rintro ⟨r,nr,hr⟩
    refine ⟨c⁻¹*r,mul_ne_zero (inv_ne_zero nz) nr,fun j => ?_⟩
    have a := hr j
    rw [← start] at a
    have t := A.send_path (T j) q (h j) (near j) 0 1 _ a
    rw [stop] at t
    have d := A.sends_smul (q 1) t c⁻¹
    rw [inv_smul_smul₀ nz,smul_smul] at d
    exact d
  · rintro ⟨r,nr,hr⟩
    refine ⟨c*r,mul_ne_zero nz nr,fun j => ?_⟩
    have a := A.sends_smul (q 1) (hr j) c
    rw [← stop,smul_smul] at a
    have t := A.send_path (T j) q (h j) (near j) 1 0 _ a
    rw [start] at t
    exact t

include pc in
theorem constant_columns : IsLocallyConstant (A.SendsAll b v) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  choose D h e using fun j => patch_at M (A.route.lift x) (A.entry b x j)
  choose r hr g using fun j => A.covered_along (D j).U (D j).op (x := x) (h j).sub
  let B := {y : (H₀).Mark | ∀ j, (D j).At (A.route.lift y) ∧
    ∀ z ∈ sector (r j), A.Reaches (D j).U y z}
  have hb : B ∈ 𝓝 x := eventually_all.mpr fun j =>
    (((A.route.lift.continuous.tendsto x).eventually ((D j).near (h j))).and (g j))
  filter_upwards [pathComponentIn_mem_nhds hb] with y hy
  have joined : JoinedIn B x y := hy
  let p := joined.somePath
  let f := p.toContinuousMap
  have hf (t) : f t ∈ B := joined.somePath_mem t
  have a (j : I) (t) : (D j).At (A.route.lift (f t)) := (hf t j).1
  have s (j : I) : (D j).read (a j 0) = A.entry b (f 0) j := by
    have ez : f 0 = x := p.source
    have k : ∀ y, y = x → ∀ l : (D j).At (A.route.lift y), (D j).read l = A.entry b y j := by
      intro y ey l
      subst y
      exact e j
    exact k _ ez _
  have c := A.compare_path b pc v D f a
    (fun j => (near_sector (hr j)).mono fun z hz t => (hf t j).2 z hz) s
  rw [show f 0 = x from p.source,show f 1 = y from p.target] at c
  exact propext c.symm

include pc in
theorem all_columns (zero : A.SendsAll b v (H₀).zero) (x : (H₀).Mark) :
    A.SendsAll b v x :=
  ((A.constant_columns b pc v).apply_eq_of_preconnectedSpace (H₀).zero x).mp zero

#print axioms compare_path
#print axioms all_columns
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
