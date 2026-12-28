module
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise

/-! A homotopy of pairs can be used before taking the ambient quotient.
The ambient map and boundary map need not be embeddings. -/
@[expose] public noncomputable section
set_option maxHeartbeats 500000
namespace AbsoluteHodge.Bridge.Disk.Slide
open OAI.NumberTheory.Transcendence Betti
variable {X D Y E Z P : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace P]
    {R : Type} [Ring R] {i : ℤ}

def level (X : Type) [TopologicalSpace X] (p : P) : C(X,X × P) :=
  (ContinuousMap.id _).prodMk (.const _ p)

theorem pair [ContractibleSpace P] (u : C(D,X)) (v : C(E,Y))
    (f : C(X × P,Y)) (g : C(D × P,E))
    (w : f.comp ((u.comp ContinuousMap.fst).prodMk .snd) = v.comp g)
    (p p' : P)
    (a a' : C(X,Y)) (b b' : C(D,E))
    (l : a.comp u = v.comp b) (l' : a'.comp u = v.comp b')
    (ap : a = f.comp (level X p)) (bp : b = g.comp (level D p))
    (ap' : a' = f.comp (level X p')) (bp' : b' = g.comp (level D p'))
    (x : relCohom R v i) :
    relPullH R u v a b l i x = relPullH R u v a' b' l' i x := by
  let H : C(D × P,X × P) := (u.comp .fst).prodMk .snd
  obtain ⟨d,hd⟩ := (relPullH_bijective R H u .fst .fst rfl
    (pullH_bijective_triv R .fst (Homeomorph.refl (X × P)) (fun _ => rfl))
    (pullH_bijective_triv R .fst (Homeomorph.refl (D × P)) (fun _ => rfl)) i).surjective
      (relPullH R H v f g w i x)
  have aux (t : P) (a : C(X,Y)) (b : C(D,E)) (l : a.comp u = v.comp b)
      (ap : a = f.comp (level X t)) (bp : b = g.comp (level D t)) :
      relPullH R u v a b l i x = d := by
    subst a b
    rw [← relPullH_comp_apply R u H (level X t) (level D t) rfl v f g w,← hd]
    exact (relPullH_comp_apply R u H (level X t) (level D t) rfl u .fst .fst rfl d).trans
      (DFunLike.congr_fun (relPullH_id R u i) d)
  exact (aux p a b l ap bp).trans (aux p' a' b' l' ap' bp').symm

theorem vanish (u : C(D,X)) (v : C(E,Y)) (r : C(X,E)) (x : relCohom R v i) :
    relPullH R u v (v.comp r) (r.comp u) rfl i x = 0 := by
  let w := relPullH R (.id E) v v (.id E) rfl i x
  have hz : πH R (.id E) i w = 0 := by
    simpa using pullH_πH R (.id E) w
  obtain ⟨z,hz⟩ := (exact_δH_πH R (.id E) (sub_add_cancel i 1) w).mp hz
  have e : w = 0 := by
    rw [← hz]
    simpa using δH_pullH R (.id E) (sub_add_cancel i 1) z
  exact (relPullH_comp_apply R u (.id E) r (r.comp u) rfl v v (.id E) rfl x).symm.trans
    ((congrArg (relPullH R u (.id E) r (r.comp u) rfl i) e).trans (map_zero _))

end AbsoluteHodge.Bridge.Disk.Slide
