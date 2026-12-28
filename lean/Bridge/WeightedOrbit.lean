module
public import Bridge.WeightedSquare
public import Bridge.WeightedWinding

/-! Transfer the readings of nilpotent orbits, including arbitrary turns. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
variable [Digit] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {S : Scale ℕ} {Z : Type} {b : ℕ → MarkedOrbitBranch W Z}
    {X : Screen W m} {Y : Screen W n}
    {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[Digit.val]


variable {L : GL m ℤ} {R : GL n ℤ}


variable [FullBand.Core] {k : LogScale S.U} {N : ℕ}
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {i : Γ → Z} (p : ∀ g j, Pick (b j).leaf (i g))
    (d : Γ → ℕ → ℤ)


def displace (V : GL m (UltraGerm S.U ℂ)) (s : Score S m) : Score S m :=
  { s with F := push V.val s.F, G := push V.val s.G }

omit [FullBand.Core] in
theorem displace_pack (V : GL m (UltraGerm S.U ℂ)) (s : Score S m) :
    (displace V s).pack = moved V s.pack := by
  refine Pack.ext ?_ ?_
  · rfl
  funext r
  fin_cases r <;> rfl

abbrev Shifted (S : Scale ℕ) (X : Screen W m) (p : ∀ g j, Pick (b j).leaf (i g))
    (L : GL m ℤ) (d : Γ → ℕ → ℤ)
    (P : Γ → GL m (UltraGerm S.U ℂ)) (g : Γ) :=
  displace (P g) (spun L (d g) (X.score S b (p g)))

variable (U : Γ → GL m (UltraGerm S.U ℂ)) (V : Γ → GL n (UltraGerm S.U ℂ))

omit [FullBand.Core] in
theorem GradedMap.shift (h : GradedMap X Y A)
    (inert : A * L.val = R.val * A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N) :
    ∃ M, Intertwines N (Shifted S X p L d U) (Shifted S Y p R d V)
      (fun _ _ => A) (fun _ => A.map dy) M := by
  obtain ⟨M,t⟩ := h.pair p d inert cl fx fy
  refine ⟨M,?_,?_,t.sw,t.dw,t.commute⟩
  · intro g
    rw [Shifted,displace_pack]
    exact moved_valid (t.src g)
  · intro g
    rw [Shifted,displace_pack]
    exact moved_valid (t.dst g)

theorem GradedMap.displaced_sub (h : GradedMap X Y A) (anc : Anchors T P)
    (inert : A * L.val = R.val * A) (split : RetractsW X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N)
    (l : ∀ g, BoundedChange k X.wt (U g)) (r : ∀ g, BoundedChange k Y.wt (V g))
    (square : ∀ g, matrixGerm S.U (fun _ => A.map cx) * (U g).val =
        (V g).val * matrixGerm S.U (fun _ => A.map cx))
    (read : Reads T P (Shifted S Y p R d V)) :
    Reads T P (Shifted S X p L d U) := by
  obtain ⟨M,xy⟩ := h.shift p d U V inert cl fx fy
  apply read.comap anc xy
  intro g
  rw [Shifted,Shifted,displace_pack,displace_pack]
  exact moved_inj (l g) (r g) (square g) (h.inj (p g) k (T g).ξ cl split)

theorem GradedMap.displaced_quot (h : GradedMap X Y A) (anc : Anchors T P)
    (inert : A * L.val = R.val * A) (split : SplitsW X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (fx : X.Fits N) (fy : Y.Fits N)
    (l : ∀ g, BoundedChange k X.wt (U g)) (r : ∀ g, BoundedChange k Y.wt (V g))
    (square : ∀ g, matrixGerm S.U (fun _ => A.map cx) * (U g).val =
        (V g).val * matrixGerm S.U (fun _ => A.map cx))
    (read : Reads T P (Shifted S X p L d U)) :
    Reads T P (Shifted S Y p R d V) := by
  obtain ⟨M,xy⟩ := h.shift p d U V inert cl fx fy
  apply read.map anc xy
  intro g
  rw [Shifted,Shifted,displace_pack,displace_pack]
  exact moved_onto (l g) (r g) (square g) (h.onto (p g) k (T g).ξ cl split)

end AbsoluteHodge.Bridge.OrbitFrame
