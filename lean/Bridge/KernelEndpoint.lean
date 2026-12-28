module
public import Bridge.KernelFinish
public import Bridge.BundleDecorated
public import Bridge.BundleFinal
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure

/-! On the connected decorated pencil, only two comparisons remain.
Their witnesses need not coincide: the marked specialization is constant
on every sufficiently small sector, and the limit check only sees this
matrix. The arithmetic check is kept at its own marked point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter
open OAI.NumberTheory.Transcendence IteratedPeriods Betti SFT
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix Disk Disk.Shore RankTest RankTest.Tate
set_option maxHeartbeats 2600000

section
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} {i : ℤ}

abbrev actual (e : i = (M.d : ℤ)) (A : PencilModel W M a)
    (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)
    (z : ℂ) (hx : portion A.Q.main (tubeDomain A N)
      (A.Q.C.W.loc (A.Q.T.atZ A.Q.H.zero z))) : Before (i := i) A := by
  subst i
  exact specializeAt A N (x := A.Q.T.atZ A.Q.H.zero z) hx

def FrequentlyOnTube (e : i = (M.d : ℤ)) (A : PencilModel W M a)
    (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)
    (P : Before (i := i) A → ℂ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ z ∈ sector δ,
    ∀ hx : portion A.Q.main (tubeDomain A N) (A.Q.C.W.loc (A.Q.T.atZ A.Q.H.zero z)),
      NearSpecial A (actual e A N z hx) z → P (actual e A N z hx) z

end

section
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a) (X : HodgeSystem 2 W (I × Unit))
local notation "S₀" => overMark M W.zero
local notation "D₀" => A.Q.H
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C

def Ar (sp : Before (i := i) A) (z : ℂ) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t)
      (r : (C₀).W.Route ((C₀).W.loc ((T₀).atZ (D₀).zero z)) ((C₀).W.loc ((T₀).atZ (D₀).zero z))),
      Transports ((C₀).setting (D₀).zero z) ((C₀).setting (D₀).zero z) σ.toRingHom r →
      (A.B.V.tr ((T₀).atZ (D₀).zero z) ((T₀).atZ (D₀).zero z) r).val *
        (specialized M b e (projectSpecial A sp)).map (algebraMap ℚ ℚ_[2]) =
        (specialized M b e (projectSpecial A sp)).map (algebraMap ℚ ℚ_[2]) *
        ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val

def AtLimit (sp : Before (i := i) A) : Prop :=
  LimitChecks (X.pull A.route) (T₀) A.B.V (specialized M b e (projectSpecial A sp))

variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)

theorem combine (G : Decorated A)
    (ar : FrequentlyOnTube e A N (Ar b e A X))
    (lim : FrequentlyOnTube e A N (fun sp _ => AtLimit b e A X sp)) :
    ∃ (sp : Before (i := i) A) (z : ℂ), NearSpecial A sp z ∧ Remaining b e A X sp z := by
  subst i
  obtain ⟨r,pos,near⟩ := remaining_zero A N G
  obtain ⟨s,ps,small,hd⟩ := covered A N
  have hp := lt_min pos ps
  obtain ⟨z,hz,lhs⟩ := ar _ hp
  obtain ⟨w,hw,rhs⟩ := lim _ hp
  have zr : z ∈ sector r := by
    change ‖Puiseux.q z‖ < r
    exact lt_of_lt_of_le hz (min_le_left r s)
  have wr : w ∈ sector r := by
    change ‖Puiseux.q w‖ < r
    exact lt_of_lt_of_le hw (min_le_left r s)
  have zs : z ∈ sector s := by
    change ‖Puiseux.q z‖ < s
    exact lt_of_lt_of_le hz (min_le_right r s)
  have ws : w ∈ sector s := by
    change ‖Puiseux.q w‖ < s
    exact lt_of_lt_of_le hw (min_le_right r s)
  obtain ⟨hzx,nz,ker⟩ := near z zr
  obtain ⟨hwx,nw,_⟩ := near w wr
  refine ⟨_,z,nz,ker,lhs hzx nz,?_⟩
  change AtLimit b rfl A X (specializeAt A N (x := (T₀).atZ (D₀).zero z) (hd z zs))
  rw [same A N ps small hd zs ws]
  exact rhs hwx nw

#print axioms combine
end

def ArithmeticComparison : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∀ A : PencilModel H M a, Decorated A → RelatedCycles A →
    ∀ N : Disk.Nearby.Extension (overMark M H.zero).special M.d,
      FrequentlyOnTube e A N (Ar b e A (middleTwist R a))

def LimitComparison : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∀ A : PencilModel H M a, Decorated A → RelatedCycles A →
    ∀ N : Disk.Nearby.Extension (overMark M H.zero).special M.d,
      FrequentlyOnTube e A N (fun sp _ => AtLimit b e A (middleTwist R a) sp)

theorem connected_seed (ar : ArithmeticComparison) (lim : LimitComparison) : ConnectedSeed := by
  intro W _ Z a n hn b A pos sm aff dim co hz lat rail j k
  obtain ⟨H,f,M,c,x,pt,hi,d,af,_,l,r⟩ := framed_marking dim hz lat rail
  have eq : (Sp.map f.ψ).pt (H.seat (H.loc H.zero)) = W.seat (W.loc W.zero) :=
    f.seatOfEq ((f.loc_lift H.zero).symm.trans (congrArg W.loc pt))
  have pc : PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) :=
    (x.ptHomeo eq).symm.surjective.pathConnectedSpace (x.ptHomeo eq).symm.continuous
  have e : 2*(a:ℤ) = (M.d : ℤ) := by omega
  obtain ⟨L,G,cycles⟩ := connected_decorated M pos hi e
  obtain ⟨N⟩ := tube_extension (overMark M H.zero) M.d
  obtain ⟨sp,z,near,cmp⟩ := combine c e L (middleTwist (A.pull f) a) N G
    (ar H hi M a n c (A.pull f) pos e af pc l r (j.pull f) (k.pull f) L G cycles N)
    (lim H hi M a n c (A.pull f) pos e af pc l r (j.pull f) (k.pull f) L G cycles N)
  have h := at_boundary_near c e L _ (supply_of_cycles L e cycles) near cmp
  let := GriffithsVariation.holds
  let := HorizontalClosure.holds
  have hor := (GriffithsVariation.horizontal (Compatible.single M.toSnPair) r).tensor
    (HodgeSystem.Horizontal.powers 2 H Unit a)
  obtain ⟨D,g,p,u⟩ := AtBoundary.realize M c e h hor
  refine ⟨D,f.comp g,pt.comp p,?_⟩
  rw [HodgeSystem.pull_comp]
  simpa only [middleTwist,HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers] using u

theorem absolute_of_ar_limit (ar : ArithmeticComparison) (lim : LimitComparison) : JSP001047 :=
  absolute_of_affine_seed (seed_connected (connected_seed ar lim))

#print axioms connected_seed
#print axioms absolute_of_ar_limit
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
