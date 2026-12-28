module
public import Bridge.ChartInfinity
public import Bridge.ChartGate
public import Bridge.ChartResult
public import Bridge.BundleGate
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell SFT ProjectiveLine
attribute [local instance] Analytic.Connectivity.assembled AnalyticMoves.assembled AnRegular.assembled
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem connected_decorated {H : Hall} (M : AffineCompactification H.A)
    [PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero)))] {a : ℕ} (pos : 0 < a)
    (inj : Function.Injective H.a) (e : 2*(a:ℤ) = (M.d : ℤ)) :
    ∃ A : PencilModel H M a, Decorated A ∧ RelatedCycles A := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (Gate.choose_coefficients inj M (show M.d = 2*a by omega))
  obtain ⟨W,alg,F,j,ι,ft,d,A,B,D,pt,wi,S,zero,jet,gate,⟨E⟩⟩ := hn (n+n) (by omega) ⟨n,rfl⟩
  let M' := M.baseChange F.ψ
  have pc : PathConnectedSpace (M'.U.pt (W.seat (W.loc W.zero))) := gate_connected (X := M.U) pt
  rw [W.loc_zero] at pc
  have pc' : PathConnectedSpace (M'.U.pt (Sp.pt W.a.toRingHom)) := pc
  have := connected_ambient M' (Sp.pt W.a.toRingHom)
  have := projective M'
  have := IsProjective.isProper (ambient M').π
  have := (snc M').smooth
  let s : W.A →ₐ[ℚ] ℂ := ⟨W.a.toRingHom,by
    intro r
    exact DFunLike.congr_fun (Subsingleton.elim (W.a.toRingHom.comp (algebraMap ℚ W.A))
      (algebraMap ℚ ℂ)) r⟩
  have sn : (ambient M').π.SNC (fun _ : Unit => E.I) :=
    E.ok.restrict (e := fun _ => none) (Function.injective_of_subsingleton _)
  have h : Arc.atPoint s D ∈ Chart.regular (ambient M') W.a.toRingHom d :=
    Chart.System.at_member W.a.toRingHom s (fun _ => rfl) sn (by rw [gate]; exact E.st)
  obtain ⟨G,v,N,pr,op,cut,cn,_,tr,pl⟩ := Chart.patch S (dimension M') sn E.st h
  have ofi := Chart.one_fiber S j.ample G pr v tr pl.cofinite
  exact gate_decorated F pos pt wi j e d S.reg A B D zero jet (gate.symm ▸ E) s (fun _ => rfl)
    G pr op cut ofi cn pl

#print axioms connected_decorated
end AbsoluteHodge.Bridge.Affine.Pencil

