module
public import Bridge.OrbitRealContravariant
public import Bridge.OrbitRealPolar
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations

/-! Transport the positive flag and its antipodal relation together.
The comparison used here only concerns complex fibers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : Pairing I} {D : Pairing J} {F : Filtration I} {G : Filtration J}

theorem transport_antipodal (a : Antipodal B 0 F) (l : D.L = B.L)
    (e : (I → ℂ) ≃ₗ[ℂ] (J → ℂ))
    (bar : ∀ x, e (star x) = star (e x))
    (iso : ∀ x y, D.h (e x) (e y) = B.h x y)
    (mem : ∀ p x, e x ∈ G p ↔ x ∈ F p) :
    Antipodal D 0 G := by
  constructor
  · constructor
    · intro i j hij x hx
      obtain ⟨v,rfl⟩ := e.surjective x
      exact (mem i v).mpr (a.1.anti hij ((mem j v).mp hx))
    · change G (-(D.L : ℤ)) = ⊤
      rw [l]
      apply top_unique
      rintro x _
      obtain ⟨v,rfl⟩ := e.surjective x
      exact (mem _ _).mpr (a.1.top.symm ▸ Submodule.mem_top)
    · change G ((D.L : ℤ)+1) = ⊥
      rw [l]
      apply bot_unique
      intro x hx
      obtain ⟨v,rfl⟩ := e.surjective x
      have hv := (mem _ _).mp hx
      have bot : F ((B.L : ℤ)+1) = ⊥ := a.1.bot
      rw [bot,Submodule.mem_bot] at hv
      rw [hv,map_zero]
      exact Submodule.zero_mem _
    · intro i x hx hn ho
      obtain ⟨v,rfl⟩ := e.surjective x
      change 0 < (-1:ℝ)^i * (D.h (e v) (e v)).re
      rw [iso]
      apply a.1.pos i v ((mem _ _).mp hx) (fun h => hn (by rw [h,map_zero]))
      intro w hw
      exact (iso w v).symm.trans (ho _ ((mem _ _).mpr hw))
  intro i x
  obtain ⟨v,rfl⟩ := e.surjective x
  rw [← bar,mem,a.2]
  constructor
  · intro h y hy
    obtain ⟨w,rfl⟩ := e.surjective y
    exact (iso w v).trans (h w ((mem _ _).mp hy))
  · exact fun h w hw => (iso w v).symm.trans (h _ ((mem _ _).mpr hw))

end AbsoluteHodge.Bridge.Disk
