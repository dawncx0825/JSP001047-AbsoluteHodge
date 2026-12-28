module
public import Bridge.OrbitRealRamified
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! Over the ordinary locus the frame *is* the pullback of the pre-ramified
equation by the power map. No restriction on the ramification index. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Polynomial Scheme.Hom
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    {c : Bubble σ} {r : ℕ} {T : Scheme.{0}} {l : T ⟶ Sp ℚ[X]} {u : T ⟶ P σ}

def power (n : ℕ) : Sp ℚ[X] ⟶ Sp ℚ[X] := Sp.map (eval₂RingHom C (X^n))

theorem power_coord (n : ℕ) (a : ℚ[X]) :
    (l ≫ power n).spCoord a = l.spCoord (a.comp (X^n)) := by
  rw [power,spCoord_comp_map]
  rfl

omit [Fintype σ] in
theorem unwind (h : Admits (Arc.wind c r) l u) :
    Admits c (l ≫ power r) u := by
  have k (z : T) : IsUnit (l.spCoord (X+1) z * l.spCoord (c.Q.comp (X^r)) z) := by
    simpa only [Arc.wind,map_mul,Pi.mul_apply] using h.unit z
  have cancel {f g : T.Raw} (e : l.spCoord (X+1) * f = l.spCoord (X+1) * g) :
      f = g := funext fun z => (isUnit_of_mul_isUnit_left (k z)).mul_left_cancel
        (congrFun e z)
  constructor
  · intro z
    rw [power_coord]
    exact isUnit_of_mul_isUnit_right (k z)
  · intro j
    rw [power_coord,power_coord]
    apply cancel
    simpa only [Arc.wind,map_mul,mul_assoc] using h.s j
  · rw [power_coord,power_coord]
    apply cancel
    simpa only [Arc.wind,map_mul,mul_assoc] using h.t

def naive (A : Trial F σ) (b : Bubble σ) : (Cusp.Space F.X).Raw :=
  let p := (prod.snd : Cusp.Space F.X ⟶ _).spCoord
  A.toSeed.eqn prod.fst (p b.Q) (fun j ↦ p (b.P j)) (p b.R)

theorem naive_reg (A : Trial F σ) (b : Bubble σ) :
    ((prod.fst ≫ A.x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg (naive A b) :=
  A.reg_arc b

theorem naive_pull (h : Admits (Arc.wind c r) l u)
    {Z : Scheme.{0}} {p : Z ⟶ A.S.X} {q : Z ⟶ T} (sq : IsPullback p q A.f u) :
    (prod.lift (p ≫ A.p) q).IsHypersurface
      ((prod.map (𝟙 _) (l ≫ power r)).rawMap (naive A c)) := by
  have t := unwind h
  exact A.arc_pull (b := c) ⟨t.unit,t.s,t.t⟩ sq

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
