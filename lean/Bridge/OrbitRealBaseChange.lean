module
public import Bridge.OrbitRealReadout
public import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! The comparison of total spaces is supplied by a Cartesian square
of schemes. It is enough to identify the ambient points over the
chosen parameter, with no choice of local trivializations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti

variable {W : Hall} {X B S : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {P : VanPacket X B} {g : C(S,P.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}
    {T A : Scheme.{0}} {m : Y.X ⟶ T} {h : T ⟶ A} {u : Sp W.A ⟶ A}
    (pb : IsPullback m Y.π h u) (φ : C(X,T.pt ℂ))
    (hbase : ∀ s x, P.f x = (g s).val → h.pt (φ x) = u.pt (W.seat (l s)))

def cartesian : Projection P g l Y where
  src :=
    { toFun := fun q => pb.ptLift (φ q.val.1) (W.seat (l q.val.2)) (hbase _ _ q.property)
      continuous_toFun := by
        apply pb.isEmbedding_pt.continuous_iff.mpr
        exact ((φ.continuous.comp continuous_subtype_val.fst).prodMk
          (W.seat.continuous.comp (l.continuous.comp continuous_subtype_val.snd))).congr
          fun q => Prod.ext (pb.ptLift_fst ..).symm (pb.ptLift_snd ..).symm }
  square q := pb.ptLift_snd _ _ (hbase _ _ q.property)

theorem point_val (t : S) (x : P.Y (g t)) :
    m.pt (((cartesian pb φ hbase).atPoint t) x).val = φ x.val :=
  pb.ptLift_fst _ _ (hbase t _ x.property)

theorem point_bijective (t : S)
    (bij : Set.BijOn φ (P.Y (g t)) {z | h.pt z = u.pt (W.seat (l t))}) :
    Function.Bijective ((cartesian pb φ hbase).atPoint t) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply bij.injOn x.property y.property
    exact (point_val pb φ hbase _ _).symm.trans
      ((congrArg (fun v => m.pt (Subtype.val v)) e).trans (point_val pb φ hbase _ _))
  intro y
  have hy : h.pt (m.pt y.val) = u.pt (W.seat (l t)) :=
    (pb.pt_comm y.val).trans (congrArg u.pt y.property)
  obtain ⟨x,hx,e⟩ := bij.surjOn hy
  refine ⟨⟨x,hx⟩,Subtype.ext (pb.pt_ext ?_ ?_)⟩
  · exact (point_val pb φ hbase _ _).trans e
  · exact ((cartesian pb φ hbase).atPoint t _).property.trans y.property.symm

theorem point_homeomorph (t : S)
    (bij : Set.BijOn φ (P.Y (g t)) {z | h.pt z = u.pt (W.seat (l t))})
    [T2Space (Y.pt (W.seat (l t)))] :
    IsHomeomorph ((cartesian pb φ hbase).atPoint t) := by
  have : CompactSpace (P.Y (g t)) :=
    isCompact_iff_compactSpace.mp (P.proper.isCompact_preimage isCompact_singleton)
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    ((cartesian pb φ hbase).atPoint t) (point_bijective pb φ hbase t bij))
    ((cartesian pb φ hbase).atPoint t).continuous).isHomeomorph

end AbsoluteHodge.Bridge.Disk.Projection
