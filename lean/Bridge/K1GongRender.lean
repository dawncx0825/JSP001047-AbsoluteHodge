module
public import Bridge.K1Betti
public import Bridge.K1Paths

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open ShearCalibration Matrix Equiv Filter
open scoped Alphabet
set_option maxHeartbeats 1800000

lemma backbeat_of_intertwining [Digit] {X Y : Type} [Alphabet X] [Alphabet Y] {l d : ℕ}
    (σ : Perm X) (A B : Beat l d X Y)
    (eq : B * (margin σ).pmat ℂ = (margin σ).pmat ℂ * A) :
    A = backbeat σ B := by
  rw [mul_pmat,pmat_mul] at eq
  rw [backbeat_apply]
  ext i j
  have h := congrFun (congrFun eq (margin σ i)) j
  simpa only [submatrix_apply,id_eq,Equiv.symm_apply_apply] using h.symm

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {L : WindingLayout b a} {e : ℕ+} {t : Tent V} {i : I} {p : a.Choice i}
    {u : t.Seat} (m : L.LoopData t e) (c : b.Cast p u) (F : ThermalInput) (η : ℝ)

def betti_loops (rev : Bool) : LoopOperators F η L.X L.Y :=
  fun n j => (L.betti c).loop m.kits t.normalize t.C (pageLen F.B n) j (parts F η n j) rev

theorem gong_render (D : L.Hears t p e) (house : House t a) (hp : a.TunedIn p t.g)
    (valid : m.Valid) (n : ℕ) (j : F.ι) :
    m.gong F η p u.s (fun _ => u.root e) n j =
      render (L.relabel p u.s u.z c.y) (fun rev => betti_loops m c F η rev n j) := by
  let l := pageLen F.B n
  let d := parts F η n j
  let σ := L.relabel p u.s u.z c.y
  let s := D.performance m.rig (u.audible e)
  have loops (rev : Bool) : s.loop m.kits t.normalize t.C l j d rev =
      backbeat σ (betti_loops m c F η rev n j) := by
    apply backbeat_of_intertwining
    exact shift_loop 1 t.C l j d valid.ready (betti_match L m D house hp valid u c) rev
  change m.listen p u.s (u.root e) l j d = _
  rw [(realization_estimate L m D (u.audible e)).2]
  change double (s.loop m.kits t.normalize t.C l j d false)
    (s.loop m.kits t.normalize t.C l j d true) = _
  rw [loops,loops]
  rfl

#print axioms gong_render
end AbsoluteHodge.Bridge.K1
