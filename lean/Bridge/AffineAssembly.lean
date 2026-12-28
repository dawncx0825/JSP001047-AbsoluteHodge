module
public import Bridge.AffineOrdinary

/-! Use the actual affine replacement on the JSP path. No hypothesis on
the existence of slices, their descent, or marked injectivity remains. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk
set_option maxHeartbeats 1800000

abbrev OrdinarySpreading := CommonSpreading @OrdinarySource

def AffineCusp : Prop :=
  ∀ (W : Hall), Function.Injective W.a →
  ∀ (Z : SchFT W.A) (a n : ℕ)
    (b : Marking W (Fin n) (Cell.single Z) (2*(a:ℤ))) (A : HodgeSystem 2 W (Fin n)),
    0 < a → Smooth Z.π → IsAffine Z.X → (∀ z, Z.π.rdim z = 2*a) →
    Compatible (Cell.single Z) → b.Lattice → b.DefinesRail A →
    A.Integral → A.BettiIntegral →
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ RelativeData ((middleTwist A a).pull f)

theorem cusp_of_ordinary (h : OrdinarySpreading) (c : AffineCusp) : CuspSpreading := by
  intro V Y proj d dim p n m b X hl hm geo sound hi int H F pt inj
  obtain ⟨D,f,hf,u⟩ := h V Y proj d dim p n m b X hl hm geo sound hi int H F pt inj
  obtain ⟨L,g,hg,gen,Z,a,l,k,A,ha,sm,aff,dz,comp,lat,rail,j,t,both⟩ := u.cut
  obtain ⟨M,v,hv,s⟩ := c L gen Z a l k A ha sm aff dz comp lat rail j t
  have r := both.pull v
  refine ⟨M,f.comp (g.comp v),hf.comp (hg.comp hv),?_⟩
  simp only [Panel.pull_comp] at r ⊢
  exact ⟨s.seeded.of_sq r.1,s.seeded.of_sq r.2⟩

theorem absolute_of_ordinary (h : OrdinarySpreading) (c : AffineCusp) : JSP001047 :=
  absolute_of_cusp (cusp_of_ordinary h c)

#print axioms cusp_of_ordinary
#print axioms absolute_of_ordinary
#check absolute_of_ordinary
end AbsoluteHodge.Bridge.RankTest
