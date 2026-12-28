module
public import Bridge.RankMoving
public import Bridge.SeedMeter
public import Bridge.OrbitFrameReading

/-! Test an arrow with two allowed size queries. Equality of the readings
transports a map from the unit object. The wire-side action is inverse
transpose, as in the dual of the row system. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter OrbitFrame OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
attribute [local instance] binary
set_option maxHeartbeats 1000000
local notation "Key" => InsertionMatch.Key
local notation "Z" => ℤ_[2]
variable {I : Type} [Fintype I] {S : Scale ℕ} {K : ℕ → Region} [S.Brief K]
    {J : Type} {n : J → Type} [∀ j, Fintype (n j)]
    (P : ∀ t : Table S n, t.C.Obj (Key Unit K))
    (Y : ∀ t : Table S n, t.C.Obj (Key I K))
    (x : ℕ → Matrix I Unit Z)

def query (b : Bool) (t : Table S n) : ℝ :=
  if b then t.C.size (P t ⊔ t.C.back (fun i => copP (K i) (x i)) (Y t))
  else t.C.size (P t)

theorem query_ok (hp : Expressible P) (hy : Expressible Y) (b : Bool) :
    Measurement (query P Y x b) := by
  cases b
  · exact .size hp
  · exact .size (hp.sup (.back _ hy (.base (.cold (Few.tag S Unit K)))))

theorem map_iff_query (t : Table S n) :
    t.C.Map (fun i => copP (K i) (x i)) (P t) (Y t) ↔
      query P Y x true t = query P Y x false t := by
  rw [← t.C.back_le_iff]
  simp only [query,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · intro h
    rw [sup_eq_left.mpr h]
  · intro h
    exact sup_eq_left.mp (t.C.eq_of_size_le le_sup_left h.le).symm

variable [DecidableEq I]

theorem translated_map (t u : Table S n)
    (agree : ∀ b, query P Y x b t = query P Y x b u)
    (home : t.C.Map (fun i => copP (K i) (x i)) (P t) (Y t))
    (A : u.C.Obj (Key I K)) (g : ℕ → GL I Z)
    (read : Y u = u.C.run (fun i => relay (K i) (g i)) A) :
    u.C.Map (fun i => copP (K i) ((g i)⁻¹.valᵀ * x i)) (P u) A := by
  have h := (map_iff_query P Y x u).mpr
    ((agree true).symm.trans (((map_iff_query P Y x t).mp home).trans (agree false)))
  rw [← u.C.back_le_iff,read,run_back,← u.C.back_comp] at h
  simp_rw [relay_symm,← copP_mul] at h
  exact u.C.back_le_iff.mp h

/-- Packet matching need only identify the translated column modulo the
length of the band. The target is read locally before the return relay. -/
theorem twoArrows_of_queries {L : ℕ → Region} [S.Brief L]
    (t u : Table S n) (A : u.C.Obj (Key I K)) (g : ℕ → GL I Z)
    (read : Y u = u.C.run (fun i => relay (K i) (g i)) A)
    (len : ∀ j, (K j).len = (L j).len + (L j).len)
    (room : 0 < S.span (Key Unit L))
    (upper : u.C.forward (fun j => fall _ (K j) (L j)) (P u) = ⊥)
    (lower : u.C.back (fun j => rise _ (L j) (K j)) A = ⊤)
    (v : I → ℚ_[2]) (a : ℕ → GL I ℚ_[2]) (y : ℕ → Matrix I Unit Z)
    (hx : ∀ j i, (x j i () : ℚ_[2]) = v i)
    (hy : ∀ j i, (y j i () : ℚ_[2]) = ((a j).val *ᵥ v) i)
    (residue : ∀ᶠ j in S.U, ∀ i, PadicInt.toZModPow (K j).len (((g j)⁻¹.valᵀ * x j) i ()) =
        PadicInt.toZModPow (K j).len (y j i ()))
    (home : t.C.Map (fun i => copP (K i) (x i)) (P t) (Y t))
    (local_map : u.C.Map (fun i => copP (K i) (x i)) (P u) A)
    (agree : ∀ b, query P Y x b t = query P Y x b u) :
    TwoArrows v a (fun j => (L j).len) := by
  refine ⟨S,K,L,inferInstance,inferInstance,u.C,P u,A,len,fun _ => rfl,room,upper,lower,
    x,y,hx,hy,local_map,?_⟩
  refine (translated_map P Y x t u agree home A g read).congr' ?_
  filter_upwards [residue] with j hj
  rw [copP_eq,copP_eq]
  exact congrArg cop (Matrix.ext fun i _ => hj i)

#print axioms query_ok
#print axioms twoArrows_of_queries
end AbsoluteHodge.Bridge.RankTest
