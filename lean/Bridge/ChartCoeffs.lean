module
public import Bridge.ChartSystem
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open Classical in
def atIndex (i : Option ι) : Data ι K :=
  (fun j => if some j = i then 1 else 0, if none = i then 1 else 0)

theorem linear_at [Algebra ℚ K] (d : Option ι → X.X.Raw) (i : Option ι) :
    linearSection X d (atIndex i) = d i := by
  classical
  have e (j) : component (atIndex i : Data ι K) j = if j = i then 1 else 0 := by
    cases j <;> simp [component,atIndex]
  simp only [linearSection,e]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem system_of_square [Algebra ℚ K] {B : X.X.Line}
    (ha : B.IsVeryAmple X.π) (eq : L = B^2) {w g h : X.X.Raw}
    (rw' : L.Reg w) (rg : L.Reg g) (rh : L.Reg h) :
    ∃ (κ : Type) (_ : Fintype κ) (d : Option κ → X.X.Raw) (A E D : Data κ K),
      System X L d ∧ linearSection X d A = w ∧ linearSection X d E = g ∧
      linearSection X d D = h ∧ d none = h := by
  classical
  obtain ⟨α,f,s,u,m⟩ := isVeryAmple_iff.mp ha
  let := Fintype.ofFinite α
  obtain ⟨β,b,t,v,p⟩ := isVeryAmple_iff.mp (show L.IsVeryAmple X.π by
    rw [eq]; exact ha.pow (by omega))
  let := Fintype.ofFinite β
  let I := Bool ⊕ (β ⊕ (Fin 2 → α))
  let d : Option I → X.X.Raw := fun z => z.elim h (Sum.elim (fun x => if x then g else w)
    (Sum.elim t (fun k => ∏ a, s (k a))))
  refine ⟨I,inferInstance,d,atIndex (some (.inl false)),atIndex (some (.inl true)),
    atIndex none,⟨?_,⟨β,b,t,v,p,fun i => ⟨.inr (.inl i),rfl⟩⟩,
      ⟨α,inferInstance,u.hom,s,inferInstance,u.hasCoords,fun k => ⟨.inr (.inr k),rfl⟩⟩⟩,
    linear_at _ _,linear_at _ _,linear_at _ _,rfl⟩
  rintro (_|((_ | _)|(i|j)))
  · exact rh
  · exact rw'
  · exact rg
  · exact v.reg i
  · change L.Reg (∏ a, s (j a))
    rw [eq,pow_two,Fin.prod_univ_two]
    exact (u.reg _).mul (u.reg _)

#print axioms system_of_square
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
