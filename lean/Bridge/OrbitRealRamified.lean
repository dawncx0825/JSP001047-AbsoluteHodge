module
public import Bridge.OrbitRealWinding
public import Bridge.OrbitRealPlatform
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! The ramified platform remembers its polynomial equation, including
the boundary member before ramification. -/
@[expose] public noncomputable section
set_option maxHeartbeats 880000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti PeriodBounds.MarkedSystems Curves

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)

structure Admits {T : Scheme.{0}} (b : Bubble σ) (l : T ⟶ Sp ℚ[X]) (u : T ⟶ P σ) : Prop where
  unit (z : T) : IsUnit (l.spCoord b.Q z)
  s (j : σ) : l.spCoord b.Q * u.rawMap (P.s j) = l.spCoord (b.P j)
  t : l.spCoord b.Q * u.rawMap (P.t σ) = l.spCoord b.R

theorem matched_route (b : Bubble σ) : ∃ R : D.Route b, Admits b R.l R.u := by
  let U := (Sp ℚ[X]).unitOpen (Sp.raw b.Q)
  have unit (z) : IsUnit (U.ι.spCoord b.Q z) :=
    (isUnit_rawMap U.ι _ z).mpr (Scheme.isUnit_of_mem_unitOpen z.property)
  obtain ⟨u,hu⟩ := Trial.exists_match unit
  let W := u ⁻¹ᵁ (P σ).unitOpen (Sp.raw D.q)
  obtain ⟨p,hp⟩ := exists_cut (W.ι ≫ U.ι).opensRange
  refine ⟨⟨_,W.ι ≫ U.ι,W.ι ≫ u,
    fun z => Scheme.isUnit_of_mem_unitOpen z.property,p,hp,
    fun z x h => (hu.comp W.ι).val x z h,fun z hz => ?_⟩,⟨(hu.comp W.ι).unit,(hu.comp W.ι).s,(hu.comp W.ι).t⟩⟩
  have mem : (evaluate z).support ∈ U :=
    (Sp.regAt_raw ..).mem_unitOpen.mpr ((Trial.cx_unit ..).mpr hz.1)
  obtain ⟨x,hx⟩ := (mem_range_pt_iff U.ι (evaluate z)).mpr ⟨⟨_,mem⟩,rfl⟩
  have hw : x.support ∈ W := by
    apply (Sp.regAt_raw ..).mem_unitOpen.mpr
    rw [← support_pt,← D.mem_good,(hu.val x z hx).2]
    exact hz.2
  rw [← hx,support_pt]
  exact ⟨⟨_,hw⟩,rfl⟩


variable [Analytic.Connectivity] [AnalyticMoves] [AnRegular]

theorem ramified_platform (odd : Odd F.d) :
    ∃ c : Bubble σ, Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe D.good ∧ c.val 1 = 0 ∧
      ∀ r : ℕ, r ≠ 0 → ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
        ∀ H : Hall, L ≤ H.E → ∃ P : D.Platform H,
          Admits (Arc.wind c r) (Cuts.stage P.C) P.χ := by
  obtain ⟨x,fin⟩ := D.finite_at_zero
  obtain ⟨n,γ,sharp⟩ := sharp_loops D.family.sharpPencil odd x
  obtain ⟨c,⟨j⟩,c1,v1,cp⟩ := Arc.winding_exists (U := D.good) D.family.open_good D.zero_mem γ
  refine ⟨c,⟨j⟩,c1,v1,fun r hr => ?_⟩
  let b := Arc.wind c r
  obtain ⟨hz,hm,o,v⟩ := Arc.wind_good c j c1 v1 hr
  obtain ⟨R,matchR⟩ := D.matched_route b
  have cap := cp r hr
  have bad (z : ℂ) (h : aeval z b.Q = 0) : aeval z R.p = 0 :=
    not_ne_iff.mp (fun ne => ((R.points z).mpr ne).1 h)
  obtain ⟨L,hL,supply⟩ := punctures ((R.points 1).mp o) (bad 0 hz) (bad (-1) hm)
  refine ⟨L,hL,fun H le => ?_⟩
  obtain ⟨C,h⟩ := supply H le
  obtain ⟨K,M,sq,read⟩ := D.model (u := R.travel h) (fun z => R.safe (R.leg h z))
  have := R.connected o
  refine ⟨{ C := C
            cusp := h.cusp
            large := h.large
            U := b.safe D.good
            t := ⟨1,o⟩
            g := b.map D.good
            l := R.along h
            K := K
            M := M
            b := fun s => Subtype.ext ((read _).trans (R.along_eq h s))
            e := R.start h o
            vert := ?_
            x := x
            n := n
            γ := γ
            sharp := sharp
            cap := cap
            χ := R.travel h
            frame := sq
            zero := R.back h o v },?_⟩
  · intro s
    exact (C.ptBase H.a s.val (R.leaves h s)).trans
      (C.ptBase H.a 1 (R.leaves h ⟨1,o⟩)).symm
  · have a : Trial.Match b R.l R.u := ⟨matchR.unit,matchR.s,matchR.t⟩
    have m := a.comp (R.leg h)
    rw [R.leg_eq] at m
    exact ⟨m.unit,m.s,m.t⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
