module
public import Bridge.OrbitRealFiniteSupport

/-! A third half-dimensional cycle separates two copies without using
the normal bundle self-intersection formula. The first pullback has
trace equal to the number of intersection points, and the second
pullback vanishes by disjointness. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.FiniteSupport
open Set OAI.NumberTheory.Transcendence Betti Analytic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Plots X] [Plots Y] [CompactSpace X] [Poincare]
    {d : ℕ} (hx : BettiRegular X) (hd : PureDim X d)

include hx hd in
theorem trace_finite {S : Set X} [Fintype S] :
    compactTrace ℚ X d (πH ℚ _ _ (theta ℚ d S)) = (Fintype.card S : ℚ) := by
  rw [theta_finite ℚ hx (fun x _ => PureSupport.singleton hx (hd x))]
  rw [map_sum,map_sum]
  trans ∑ _ : S, (1:ℚ)
  · refine Finset.sum_congr rfl fun x _ => ?_
    erw [subForget,πH_subPull,pullH_id]
    exact compactTrace_theta ℚ hx hd _
  · simp

include hx hd in
theorem separates {i j : C(X,Y)} {D : Set Y} {S : Set X} {n : ℤ}
    (e : n = 2*(d:ℤ)) (hs : S.Finite) (hn : S.Nonempty) (hD : PureSupport d D)
    (hi : Transverse d S D i) (hj : Disjoint (Set.range j) D) :
    ∃ a : cohom ℚ Y n, pullH ℚ i n a ≠ pullH ℚ j n a := by
  subst n
  let a := πH ℚ _ _ (theta ℚ d D)
  have hit : pullH ℚ i (2*d) a = πH ℚ _ _ (theta ℚ d S) := by
    have support := finite_support hx hs (fun x _ => PureSupport.singleton hx (hd x))
    rw [← support.subPull_theta ℚ hD hi,πH_subPull]
  have miss : pullH ℚ j (2*d) a = 0 := by
    have h : MapsTo j univ Dᶜ := fun x _ => disjoint_left.mp hj (mem_range_self x)
    unfold a
    rw [← πH_subPull j h,subPull_zero_of_range _ _ (disjoint_left.mp hj),map_zero]
  let : Fintype S := hs.fintype
  have : Nonempty S := hn.to_subtype
  refine ⟨a, fun hh => ?_⟩
  have z := trace_finite hx hd (S := S)
  rw [← hit,hh,miss,map_zero] at z
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) z.symm

end AbsoluteHodge.Bridge.Disk.FiniteSupport
