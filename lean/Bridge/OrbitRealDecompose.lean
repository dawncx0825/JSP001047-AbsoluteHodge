module
public import Bridge.OrbitRealDuality

/-! Full decomposition in the selected fiber, deduced from the sharp
relative pencil, a nonempty orthogonal subsystem, and the algebraic
marking. No irreducibility or rank count is imposed on the complement. -/
@[expose] public noncomputable section
set_option maxHeartbeats 800000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesArithmeticTransport R.toArithmeticSystem)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q))) (hf : f.Mono)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare]

include hm hf vert in
theorem decompose (hr : RichRestriction)
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (G.Y (g t))) F.r w)
      (vanishing M.slice b m f e v) = 0) (y : cohom ℚ (G.Y (g t)) F.r) :
    ∃ v w, y = vanishing M.slice b m f e v + pullH ℚ (subVal (G.Y (g t))) F.r w := by
  let z := station M (b t)
  let D := tame M.slice b
  have : Module.Finite ℚ (cohom ℚ (G.Y (g t)) F.r) :=
    Module.Finite.of_surjective (D.decode m e) (D.decode_bijective (tame_homeo _ _ t) m e).2
  let L := LinearMap.range (D.readout m f e) ⊔ LinearMap.ker (G.δ ℚ (g t))
  have sh : SharpVariation (fun r : Path t t => G.packet.tr ℚ F.d
      (.mk (r.map g.continuous))) := by
    apply (captured_sharp G.packet g t sharp cap).transport _ (.refl ..)
    intro r
    induction r with
    | mk r => exact ⟨r,fun _ => rfl⟩
  have hl : L = ⊤ := by
    refine exhaust_fiber z hr (fun r : Path t t => r.map g.continuous)
      sh L ?_ le_sup_right ?_
    · intro r x hx
      obtain ⟨_,⟨v,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u,hu⟩ := (exact_pullH_δH ℚ _ F.up w).mp hw
      obtain ⟨a,-,ha⟩ := D.realize m hm f e vert r
      rw [map_add]
      refine Submodule.mem_sup.mpr ⟨_,⟨_,ha v⟩,_,?_,rfl⟩
      exact (exact_pullH_δH ℚ _ F.up _).mpr ⟨u, by erw [← hu,G.packet.pullH_route_total]⟩
    · let v : I → ℚ := 1
      refine ⟨D.readout m f e v,Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,0,zero_mem _,add_zero _⟩,fun h => ?_⟩
      have eq := z.rich (G.hostBC (RingHom.id ℂ)) hr _ h (by
        intro x hx
        obtain ⟨w,rfl⟩ := (exact_pullH_δH ℚ _ F.up x).mp hx
        exact orth v w)
      exact one_ne_zero ((D.readout_injective m f e (tame_homeo _ _ _) hf)
        (eq.trans (map_zero _).symm))
  obtain ⟨_,⟨v,rfl⟩,w,hw,h⟩ := Submodule.mem_sup.mp
    (show y ∈ L by rw [hl];exact Submodule.mem_top)
  obtain ⟨u,rfl⟩ := (exact_pullH_δH ℚ _ F.up w).mp hw
  exact ⟨v,u,h.symm⟩

end AbsoluteHodge.Bridge.Disk.Projection
