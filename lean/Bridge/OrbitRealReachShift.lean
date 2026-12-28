module
public import Bridge.OrbitRealReachLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-! The arithmetic transport agrees with Puiseux conjugation for arbitrary log endpoints. The rational shift is independent of the common logarithmic parameter. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    (D : Centers T) {x y z : C.sky}
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (V : ArithmeticSystem p C.W I)

theorem reached : T.Reach V (reachSystem D V) := by
  constructor
  intro s z g t w g' σ h a ha
  let x : C.sky := ⟨(s,z),g⟩
  let y : C.sky := ⟨(t,w),g'⟩
  have e : rise D x y (H.via σ h) = a :=
    Matches.unique D (rise_matches D _) (Matches.algebraic D h ha)
  exact ((reach_value D V x y (H.via σ h)).trans
    (congrArg (V.tr (edge T x) (edge T y)) e)).symm

variable {s t : H.Mark} (e : H.loc s = H.loc t)

include e in
theorem same_location {z : ℂ} (g : C.Good s z) (g' : C.Good t z) :
    C.W.loc (T.atZ s z) = C.W.loc (T.atZ t z) :=
  edge_eq (T := T) (x := ⟨(s,z),g⟩) (y := ⟨(t,z),g'⟩) e rfl

theorem shift_at {z : ℂ} (g : C.Good s z) (g' : C.Good t z) :
    (reachSystem D V).shift s t e = V.shift _ _ (same_location (T := T) e g g') := by
  let S := sector (C.r (H.loc s))
  have := sector_simplyConnected (C.r_pos T.cusp (H.loc s))
  have good (u : S) : C.Good t u.val := by rw [Cage.Good,← e];exact u.property
  let f : C(S,C.W.Mark) := T.onSky.comp ⟨fun u => ⟨(s,u.val),u.property⟩,by fun_prop⟩
  let k : C(S,C.W.Mark) := T.onSky.comp ⟨fun u => ⟨(t,u.val),good u⟩,by fun_prop⟩
  let b : S := ⟨(beam T s).val.2,(beam T s).property⟩
  have eq : T.atZ t b.val = edge T (beam T t) :=
    congrArg (T.atZ t) (beam_eq (T := T) e)
  have h := V.shift_eq f k (fun u => same_location (T := T) e u.property (good u)) b ⟨z,g⟩
  have id : k b = edge T (beam T t) := eq
  have changeTarget (u v : C.W.Mark) (i : C.W.loc (f b) = C.W.loc u) (j : C.W.loc (f b) = C.W.loc v)
      (e : u = v) : V.shift (f b) u i = V.shift (f b) v j := by subst v; rfl
  exact (changeTarget _ _ _ (edge_eq (T := T) (x := beam T s) (y := beam T t) e (beam_eq e)) id).symm.trans h

end AbsoluteHodge.Bridge.Disk.Shore
