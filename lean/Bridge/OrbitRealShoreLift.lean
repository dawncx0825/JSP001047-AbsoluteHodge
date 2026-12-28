module
public import Bridge.OrbitRealShoreLisse

/-! Finite étale sections of an arbitrary auxiliary chart follow the prescribed path when the chart points themselves have conjugate Puiseux expansions. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale EtSite Cell Site OverPoint

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    {x y : R →+* ℂ}
    {s : (Arch.toGeomPt (Sp.pt x)).Lift (Sp.map (algebraMap R D))}
    {t : (Arch.toGeomPt (Sp.pt y)).Lift (Sp.map (algebraMap R D))}
    [ConnectedSpace (PrimeSpectrum R)]
    {S T : Setting R} {σ : ℂ →+* ℂ} {g : Route x y}


theorem readsAll_of_follows (h : Transports S T σ g)
    (a : Follows S T σ s.up.rv t.up.rv) : ReadsAll s t g := by
  intro B _ _ _ _ u
  have q := h.followsTrSol (readSol s u)
  have p := a.comp (RingHom.id R) u.toRingHom (fun i => u.commutes i)
  have z := PP.follows_unique h.source q p
  exact Sol.ext fun i => DFunLike.congr_fun z i

end AbsoluteHodge.Bridge.Disk.Shore
