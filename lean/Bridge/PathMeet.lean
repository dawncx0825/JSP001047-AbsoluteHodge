module
public import Bridge.PathCovered
public import Bridge.CornerShrink

/-! Read a marked nearby fiber on any open neighborhood in the fixed
ambient fiber at an arbitrary marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1100000
attribute [local instance] AnRegular.assembled

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "H₀" => A.Q.H
local notation "J₀" => comap Complex.im atTop
local notation "B₀" => Fin A.Q.rank → ℚ
variable (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x

abbrev moving (z : ℂ) := A.Q.main.pt (A.Q.C.W.seat (A.pinOver x z))

structure Meets (V : Set ((F₀).total.pt (F₀).s)) (z : ℂ) : Prop where
  good : A.Q.C.Good x z
  inside : ∀ y : A.moving x z, (⟨_, A.fiber_through good y⟩ : (F₀).total.pt (F₀).s) ∈ V

variable {V : Set ((A.alongFiber x).total.pt (A.alongFiber x).s)} {z : ℂ}

def meetMap (h : A.Meets x V z) : C(A.moving x z,V) :=
  ⟨fun y => ⟨_,h.inside y⟩,((A.through.continuous_pt.comp
    continuous_subtype_val).subtype_mk _).subtype_mk _⟩

theorem meetMap_val (h : A.Meets x V z) (y : A.moving x z) :
    (A.meetMap x h y).val.val = A.through.pt y.val := rfl

theorem meetMap_sub {U : Set ((F₀).total.pt (F₀).s)} (h : A.Meets x V z) (k : A.Meets x U z)
    (e : V ⊆ U) : (subIncl e).comp (A.meetMap x h) = A.meetMap x k := rfl

theorem near_meets (op : IsOpen V) (sub : (F₀).special ⊆ V) :
    ∀ᶠ z in J₀, A.Meets x V z := by
  obtain ⟨U,ou,e⟩ := IsInducing.subtypeVal.isOpen_iff.mp op
  obtain ⟨r,p,g⟩ := A.covered_along U ou (x := x) (by
    intro y
    have hy := sub y.property
    rw [← e] at hy
    exact hy)
  filter_upwards [near_sector p] with z hz
  have h := g.self_of_nhds z hz
  exact ⟨h.1,fun y => by rw [← e];exact h.2 y⟩

def Gives (w : cohom ℚ V M.d) (v : B₀) :=
  ∀ᶠ z in J₀, ∀ h : A.Meets x V z, readFiber A.Q.m (A.penOver x z) v =
    pullH ℚ (A.meetMap x h) M.d w

def Sends (u : subH ℚ (F₀).bdry M.d) (v : B₀) :=
  ∃ (U : Set ((F₀).total.pt (F₀).s)) (_ : IsOpen U) (sub : (F₀).special ⊆ U)
    (w : cohom ℚ U M.d), pullH ℚ (subIncl sub) M.d w = (F₀).central ℚ M.d u ∧
      A.Gives x w v

variable {u : subH ℚ (A.alongFiber x).bdry M.d} {v : Fin A.Q.rank → ℚ}

theorem sends_gives (h : A.Sends x u v) (op : IsOpen V) (sub : (F₀).special ⊆ V)
    {w : cohom ℚ V M.d} (e : pullH ℚ (subIncl sub) M.d w = (F₀).central ℚ M.d u) :
    A.Gives x w v := by
  obtain ⟨U,ou,s,b,eq,g⟩ := h
  let T : Fiber.Tube (F₀) := ⟨U,ou,s,univ,fun _ => trivial⟩
  obtain ⟨D,od,sd,l,r,er⟩ := T.shrink op sub (x := b) (eq.trans e.symm)
  unfold Gives at g ⊢
  filter_upwards [g,A.near_meets x od sd,A.near_meets x ou s] with z hz d k h
  have f := congrArg (pullH ℚ (A.meetMap x d) M.d) er
  rw [← pullH_comp_apply,← pullH_comp_apply,A.meetMap_sub x d k l,A.meetMap_sub x d h r] at f
  exact (hz k).trans f

theorem sends_smul (h : A.Sends x u v) (c : ℚ) : A.Sends x (c • u) (c • v) := by
  obtain ⟨U,ou,s,b,eq,g⟩ := h
  refine ⟨U,ou,s,c • b,by rw [map_smul,eq,map_smul],?_⟩
  unfold Gives at g ⊢
  filter_upwards [g] with z hz k
  rw [map_smul,hz k,map_smul]

#print axioms near_meets
#print axioms sends_gives
#print axioms sends_smul
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
