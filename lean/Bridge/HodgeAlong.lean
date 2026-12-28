module
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import Bridge.HodgeProjector
public import Bridge.SpreadConstant
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ResReader

/-! Transfer the rational projector to the Betti groups of an actual
morphism across an arbitrary extension of embedded fields. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence Groups MumfordTate Cell
variable {k K : Type} [Field k] [Field K] [Algebra ℚ k] [Algebra ℚ K]
  {Y : SchFT K} {X : SchFT k} {u : k →ₐ[ℚ] K}
  (g : Along (single Y) (single X) (Sp.map u.toRingHom))
  (p : ℕ) (i : K →ₐ[ℚ] ℂ)
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
local notation "d" => (2*(p:ℤ))

omit [DecidableEq m] in
theorem pull_column (a : (single X).Frames (i.comp u).toRingHom d n) (b : (single Y).Frames i.toRingHom d m)
    (x : Betti (single X) d (i.comp u)) :
    LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.b b.b (restrictB g p i) *ᵥ
      (algebraMap ℚ ℂ ∘ a.b.equivFun x) =
      algebraMap ℚ ℂ ∘ b.b.equivFun (restrictB g p i x) := by
  simp only [LinearMap.toMatrixOver,Module.Basis.equivFun_apply]
  apply funext
  intro j
  rw [Function.comp_apply,← LinearMap.toMatrix_mulVec_repr a.b b.b (restrictB g p i) x]
  exact ((algebraMap ℚ ℂ).map_mulVec _ _ j).symm

variable [ArchTheory]

theorem lift_hodge_along (a : (single X).Frames (i.comp u).toRingHom d n) (b : (single Y).Frames i.toRingHom d m)
    {z : HT} {T : RSys ⊤ (Gauge (i.comp u).toRingHom) Unit}
    (hp : ((single X).gsys (i.comp u).toRingHom d a.b).Polarizable (hodgeGauge (i.comp u).toRingHom z) T)
    (x : Betti (single X) d (i.comp u)) (hx : Hodge Y p i (restrictB g p i x)) :
    ∃ w : Betti (single X) d (i.comp u), Hodge X p (i.comp u) w ∧
      restrictB g p i w = restrictB g p i x := by
  have h : i.toRingHom.comp u.toRingHom = (i.comp u).toRingHom := rfl
  let A := (single X).gsys (i.comp u).toRingHom d a.b
  let B := (single Y).gsys i.toRingHom d b.b
  let A' := A.restrict ⊤ (Gauge.res u.toRingHom h)
  let M := LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.b b.b (restrictB g p i)
  have hM : A'.IsHom B M := Gauge.res_gsys h g d a.b b.b
  have hT : (fun q => A'.T (hodgeGauge i.toRingHom q)) = fun q => A.T (hodgeGauge (i.comp u).toRingHom q) := by
    funext q
    change A.T (Gauge.res u.toRingHom h (hodgeGauge i.toRingHom q)) = _
    rw [res_hodgeGauge]
  have hex : A'.Exhausts (hodgeGauge i.toRingHom) := by
    rw [RSys.Exhausts,hT]
    exact RSys.IsMHS.exhausts a.gsys_hasMHS.isMHS
  have hP : A'.Polarizable (hodgeGauge i.toRingHom z) (T.restrict ⊤ (Gauge.res u.toRingHom h)) :=
    RSys.Polarizable.restrict le_rfl (by rw [res_hodgeGauge]; exact hp)
  have hv : M *ᵥ (algebraMap ℚ ℂ ∘ a.b.equivFun x) ∈ B.F (hodgeGauge i.toRingHom) p := by
    unfold M B
    rw [pull_column g p i a b,b.gsys_F,b.mem_F]
    exact (b.B_repr _).symm ▸ hx
  obtain ⟨w,hw,he⟩ := lift_hodge_matrix hP hex hM p (a.b.equivFun x) hv
  let y := a.b.equivFun.symm w
  have hy : a.b.equivFun y = w := LinearEquiv.apply_symm_apply _ _
  refine ⟨y,?_,?_⟩
  · have hf : A'.F (hodgeGauge i.toRingHom) = A.F (hodgeGauge (i.comp u).toRingHom) := by
      unfold RSys.F RSys.hodgePiece
      rw [hT]
    rw [hf,← hy] at hw
    unfold A at hw
    rw [a.gsys_F,a.mem_F] at hw
    unfold Hodge
    rw [← a.B_repr y]
    exact hw
  · unfold M at he
    rw [← hy,pull_column g p i a b,pull_column g p i a b] at he
    exact b.b.equivFun.injective ((algebraMap ℚ ℂ).injective.comp_left he)

end AbsoluteHodge.Bridge
