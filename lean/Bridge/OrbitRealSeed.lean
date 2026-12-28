module
public import Bridge.OrbitRealOver

/-! Generation from the seed of the actual cultivated family.
The three equations are tested on two cycles of the original X,
before passing to any member of the pencil. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1250000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix Limits
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    [Analytic.Connectivity] [AnalyticMoves] (D : Centered A)
    {g : C(S,D.family.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : D.family.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q))) (hf : f.Mono)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    {Z : SchFT H.A} [Smooth Z.π]
    [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]
    {W P : SchFT H.A} [Smooth W.π] [Smooth P.π]
    [Nonempty (P.pt (H.seat (H.loc H.zero)))]

include hm hf vert in
theorem generates_seed (wl : WeakLefschetz.Boundary) (hr : RichRestriction)
    {a : D.family.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (D.family.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : V.IntegralVariation 0)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (D.family.Y (g t))) F.r w)
      (vanishing M.slice b m f e v) = 0)
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ)) (dim : ∀ x, Z.π.rdim x = d)
    {χ : Sp C.W.A ⟶ Cultivation.P σ} (frame : IsPullback M.slice.map M.main.π A.f χ)
    (E : Sp H.A ⟶ Sp ℚ) (zero : Sp.map C.gate.ψ ≫ χ = E ≫ D.zero)
    {X : SchFT ℚ} {B : Scheme.{0}} (α : F.X.X ≅ X.X ⨯ B)
    (z : Z ⟶ X.baseChange E) (w : W ⟶ X.baseChange E)
    [IsClosedImmersion z.hom] [IsClosedImmersion w.hom]
    (u : P ⟶ Z) (v : P ⟶ W) (pb : IsPullback u v z w)
    {s s' : Sp H.A ⟶ B}
    (hz : (horizontal α E z s).rawMap A.g = 0)
    (hz' : (horizontal α E z s').rawMap A.g = 0)
    (hw : (horizontal α E w s).rawMap A.g = 0)
    (miss : Disjoint (Set.range s') (Set.range s))
    (path : Joined (s.pt (H.seat (H.loc H.zero))) (s'.pt (H.seat (H.loc H.zero))))
    (dw : ∀ x, W.π.rdim x = d) (dp : ∀ x, P.π.rdim x = 0) :
    ∃ (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  let c := M.main.cart (Sp.map C.gate.ψ)
  have sq := c.pb.paste_horiz frame
  rw [zero] at sq
  let a := (c.hom ≫ M.slice.map) ≫ A.p
  let d := Ambient.first α E (Y := M.main.baseChange (Sp.map C.gate.ψ)) a
  let l := level α (Y := M.main.baseChange (Sp.map C.gate.ψ)) a
  obtain ⟨i,hi,li⟩ := lift_level α E D sq z s hz
  obtain ⟨j,hj,lj⟩ := lift_level α E D sq z s' hz'
  obtain ⟨k,hk,lk⟩ := lift_level α E D sq w s hw
  have hi : i ≫ d = z := hi
  have hk : k ≫ d = w := hk
  have : IsClosedImmersion (i ≫ d).hom := by rw [hi]; infer_instance
  have : IsClosedImmersion (k ≫ d).hom := by rw [hk]; infer_instance
  exact generates_product M b m hm f hf e vert c hr sharp cap h orth r dim i j k u v
    d l (collapse α E) (pairing α E a) (by rw [hi,hk]; exact pb)
    (hi.trans hj.symm) li lj lk miss path dw dp (D.onto wl)

end AbsoluteHodge.Bridge.Disk.Projection
