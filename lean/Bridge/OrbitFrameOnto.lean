module
public import Bridge.OrbitFrameGerm
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.VariableExponents

/-! Full strict pushforward for the two flags. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds.ArithmeticOrbits PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] [DecidableEq n] {q : ℕ} [NeZero q]
    {u : Ultrafilter ℕ} {K : LogScale u}
    {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}
    {e : n → ℤ} {H : Pairing n} {N : ℕ}

omit [NeZero q] in
theorem source_valid (u : Ultrafilter ℕ) (e : n → ℤ) (hg : H.Pure G) (π : Proj n q)
    (L : Lift n q) (hN : 1 ≤ N) (hl : H.L ≤ N) :
    (source u e H.L G π L).Valid N := by
  have ha : Fits N (fuse u (fun _ => active e)) :=
    fuse_fits (Eventually.of_forall fun _ => (step_fits _).mono hN)
  have hd : Fits N (fuse u (fun _ => trimmed H.L G π L)) :=
    fuse_fits (Eventually.of_forall fun _ => (trimmed_fits hg π L).mono hl)
  intro r
  fin_cases r
  · exact ha
  · exact hd
  · exact hd

theorem Normal.target_valid {k : ℕ → ℝ} (h : Normal k B G π L) (u : Ultrafilter ℕ)
    (hg : H.Pure G) (hN : 1 ≤ N) (hl : H.L ≤ N) :
    (target u B G π L).Valid N := by
  have ha : Fits N (fuse u (fun _ => targetActive q)) :=
    fuse_fits (Eventually.of_forall fun _ => (step_fits _).mono hN)
  have hd : Fits N (fuse u (fun j => dormant G π L (B j))) :=
    fuse_fits (Eventually.of_forall fun j => (h.dormant_fits hg j).mono hl)
  intro r
  fin_cases r
  · exact ha
  · exact hd
  · exact hd

theorem Normal.onto (h : Normal K.height B G π L) (hu : (u : Filter ℕ) ≤ atTop)
    (hg : H.Pure G) (h0 : ∀ j, B j 0 = e) (ξ : Splits) :
    (source u e H.L G π L).Onto K ξ (target u B G π L) (matrixGerm u B) := by
  let T := matrixGerm u (fun j => right (B j) L)
  have ha : Maps (fuse u fun _ => active e) (fuse u fun _ => targetActive q)
      (matrixGerm u (fun j => castB (B j))) :=
    fuse_maps (Eventually.of_forall fun j => OrbitFrame.active_maps j (h0 j))
  have hd : Maps (fuse u fun _ => trimmed H.L G π L)
      (fuse u fun j => dormant G π L (B j)) (matrixGerm u (fun j => castB (B j))) :=
    fuse_maps (Eventually.of_forall fun j => h.maps_dormant hg j)
  have ha' : Maps (fuse u fun _ => targetActive q) (fuse u fun _ => active e) T :=
    fuse_maps (Eventually.of_forall fun j => h.right_active j (h0 j))
  have hd' : Maps (fuse u fun j => dormant G π L (B j)) (fuse u fun _ => trimmed H.L G π L) T :=
    fuse_maps (Eventually.of_forall fun j => h.right_dormant j H.L)
  refine ⟨⟨small_germ hu h.small,weight_zero _,?_⟩,⟨T,weight_zero _,h.germ_split u⟩,?_⟩
  · intro r
    rw [germ_cast]
    fin_cases r
    · exact ha
    · exact hd
    · exact hd
  · intro r
    refine ⟨T,?_,h.germ_split u,?_⟩
    · fin_cases r
      · exact ha'
      · exact hd'
      · exact hd'
    · change Thin K ξ r (turn K 0 0 T)
      rw [turn_zero]
      exact Thin.of_sub (small_germ hu h.right_small)

end AbsoluteHodge.Bridge.OrbitFrame
