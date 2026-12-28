module
public import Bridge.OrbitRealPairSlide
import Mathlib.Analysis.Convex.Contractible

/-! A relative class on a component survives in the absolute cohomology
of the union modulo ambient classes. Only a homotopy in the ambient
space relative to the boundary is required. -/
@[expose] public noncomputable section
set_option maxHeartbeats 550000
namespace AbsoluteHodge.Bridge.Disk.Slide
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X D Y E Z : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace Z]
    {R : Type} [Ring R] {i : ℤ}

theorem relative_ambient (v : C(E,Y)) (j : C(Y,Z))
    {x : relCohom R v i} {b : cohom R Z i} (h : πH R v i x = pullH R j i b) :
    ∃ z, relPullH R v (j.comp v) j (.id E) rfl i z = x := by
  have t : pullH R (j.comp v) i b = 0 := by
    rw [pullH_comp_apply,← h,pullH_πH]
  obtain ⟨z,hz⟩ := (exact_πH_pullH R (j.comp v) i b).mp t
  let p := relPullH R v (j.comp v) j (.id E) rfl i
  have he : πH R v i (x - p z) = 0 := by
    rw [map_sub,h,πH_relPullH R v (j.comp v) j (.id E) rfl,hz,sub_self]
  obtain ⟨y,hy⟩ := (exact_δH_πH R v (sub_add_cancel i 1) _).mp he
  refine ⟨δH R (j.comp v) (sub_add_cancel i 1) y + z,?_⟩
  rw [map_add,relPullH_δH R v (j.comp v) j (.id E) rfl,pullH_id,LinearMap.id_apply,
    hy,sub_add_cancel]

structure Trace (u : C(D,X)) (v : C(E,Y)) (j : C(Y,Z))
    (a : C(X,Y)) (b : C(D,E)) where
  start : a.comp u = v.comp b
  finish : C(X,E)
  run : C(X × I,Z)
  edge : C(D × I,E)
  along : run.comp ((u.comp ContinuousMap.fst).prodMk .snd) = (j.comp v).comp edge
  left : j.comp a = run.comp (level X 0)
  right : (j.comp v).comp finish = run.comp (level X 1)
  low : b = edge.comp (level D 0)
  high : finish.comp u = edge.comp (level D 1)

variable {u : C(D,X)} {v : C(E,Y)} {j : C(Y,Z)} {a : C(X,Y)} {b : C(D,E)}
    (A : Trace u v j a b)

theorem Trace.recover {x : relCohom R v i} {z : cohom R Z i}
    (h : πH R v i x = pullH R j i z) :
    relPullH R u v a b A.start i x = 0 := by
  obtain ⟨w,rfl⟩ := relative_ambient v j h
  refine (relPullH_comp_apply R u v a b A.start (j.comp v) j (.id E) rfl w).trans ?_
  have : ContractibleSpace I := (convex_Icc ..).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  exact (pair u (j.comp v) A.run A.edge A.along 0 1 (j.comp a) ((j.comp v).comp A.finish)
    b (A.finish.comp u) (by rw [ContinuousMap.comp_assoc,A.start];rfl) rfl A.left A.low
    A.right A.high w).trans (vanish u (j.comp v) A.finish w)

end AbsoluteHodge.Bridge.Disk.Slide
