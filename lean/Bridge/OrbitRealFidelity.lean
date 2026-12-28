module
public import Bridge.OrbitRealTame

/-! A fiber identification induces a bijection from all marked columns
to rational Betti cohomology, and an injection on each twisted summand. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti

variable {W : Hall} {X B S : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {P : VanPacket X B} {g : C(S,P.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}
    (D : Projection P g l Y) {n : ℤ} {t : S}
    {J : Type} [DecidableEq J] [Fintype J]

theorem read_bijective (h : IsHomeomorph (D.atPoint t)) {x : W.Pt} (e : x = l t) :
    Function.Bijective (D.read (n := n) t e) := by
  subst x
  exact (pullH_bijective ℚ _ h n).comp (Cell.singleB (W.seat (l t)) ℚ n Y).bijective

omit [DecidableEq J] in
theorem decode_bijective (h : IsHomeomorph (D.atPoint t))
    (m : Marking W J (Cell.single Y) n) {x : W.Mark} (e : W.loc x = l t) :
    Function.Bijective (D.decode m e) := by
  have eq : ⇑(D.decode m e) = D.read t e ∘ (m.b x).equivFun.symm := by
    funext v
    rw [Function.comp_apply,Module.Basis.equivFun_symm_apply,D.linear]
    rfl
  rw [eq]
  exact (D.read_bijective h e).comp (m.b x).equivFun.symm.bijective

variable {H : Hall} {C : Cage H}
    {I : Type} [DecidableEq I] [Fintype I]
    {p : ℕ} [Fact p.Prime] {q : ℤ}
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {l' : C(S,C.W.Pt)} {Z : SchFT C.W.A}
    (E : Projection P g l' Z)
    (m : Marking C.W J (Cell.single Z) n)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q)))
    (e : C.W.loc C.W.zero = l' t)

theorem readout_injective (h : IsHomeomorph (E.atPoint t)) (hf : f.Mono) :
    Function.Injective (E.readout m f e) :=
  (E.decode_bijective h m e).injective.comp (narrow_inj f hf)

end AbsoluteHodge.Bridge.Disk.Projection
