module
public import Bridge.OrbitRealReachMove

/-! At equal logarithmic parameters the ordinary identity transports every Puiseux branch to itself. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    (D : Centers T) {x y z : C.sky}

theorem edge_eq (e : H.loc (base x) = H.loc (base y)) (k : x.val.2 = y.val.2) :
    C.W.loc (edge T x) = C.W.loc (edge T y) := by
  unfold edge
  apply C.pt_ext
  · rw [T.base _ _ x.property,T.base _ _ y.property]
    exact e
  · rw [T.w _ _ x.property,T.w _ _ y.property,k]

theorem rise_dock (e : H.loc (base x) = H.loc (base y)) (k : x.val.2 = y.val.2) :
    rise D x y (H.dock e) = C.W.dock (edge_eq e k) := by
  apply Matches.unique D (rise_matches D _)
  intro B u
  obtain ⟨n,f,h,emit⟩ := exists_branch (T.reports x.property) u
  have m : ∀ a, RingHom.id ℂ (H.loc (base x) a) = H.loc (base y) a :=
    DFunLike.congr_fun e
  have id : ((C.W.dock (edge_eq (T := T) e k)).sol u).toRingHom = u.toRingHom := by
    unfold Hall.dock
    rw [Hall.sol_via,RingHom.id_comp]
  have t := (D B).acts x y _ m u ((C.W.dock (edge_eq (T := T) e k)).sol u)
  apply Sol.ext
  intro b
  refine DFunLike.congr_fun ((t ?_).trans (Hall.sol_via _ m _).symm) b
  refine ⟨n,f,h,emit,?_⟩
  intro v
  rw [id,LaurentSeries.mapHom_id]
  change LaurentSeries.HasSumAt (f v) (q (y.val.2 / (n : ℕ))) (u v)
  rw [← k]
  exact emit v

end AbsoluteHodge.Bridge.Disk.Shore
