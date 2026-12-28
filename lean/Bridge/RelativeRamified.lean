module
public import Bridge.RelativeWinding
public import Bridge.SeedAssemblyRel
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux Cell
open Disk.Layers.Front
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} (P : Sweep W j D h u)

structure Ramified (P : Sweep W j D h u) (a : ℕ) where
  H : Hall
  F : Pass H P.H
  pt : F.Pointed
  faithful : Function.Injective H.a
  C : Cage H
  one : C.aux = 1
  cusp : C.cusp
  large : C.large
  T : C.TangentialMarking
  r : ℕ
  nz : r ≠ 0
  k : Pass C.W P.C.W
  branch : Branch C P.C F r k.toHom
  sectors : Follows T P.T F r k
  rank : ℕ
  m : Marking C.W (Fin rank) (single (P.fibers.baseChange (Sp.map k.ψ))) M.d
  R : HodgeSystem 2 C.W (Fin rank)
  lat : m.Lattice
  rail : m.DefinesRail R
  pol : (R.tensor (HodgeSystem.tate 2 C.W a)).IntegralVariation 0
  nil : IsNilpotent (T.monC (R.tensor (HodgeSystem.tate 2 C.W a)) - 1)

theorem Sweep.unipotent (e : 2*(a:ℤ) = (M.d : ℤ)) : Nonempty (Ramified P a) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨l,m,R,lat,rail,v⟩ := P.integral e
  obtain ⟨r,nz,hr⟩ := power_choice P.T v
  obtain ⟨H,F,C,g,pt,hi,aux,cusp,large,b⟩ := root_line P.faithful P.one r
  obtain ⟨T⟩ := C.exists_shaft cusp
  obtain ⟨k,hk,sec⟩ := b.sectors nz T P.T
  have nil := sec.nil _ hr
  have pol := v.pull k
  simp only [HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers] at nil pol
  have : Smooth P.fibers.π := P.transverse.smooth
  have : IsProjective P.fibers.π := P.proj
  have hx := Disk.Projection.admissible (H := P.C.W) (Z := P.fibers)
  have hc := Along.isCart_singleCart (P.fibers.cart (Sp.map k.ψ))
  obtain ⟨c,hc'⟩ := BettiMarkingLaws.pull m k _ hc
  exact ⟨⟨H,F,pt,hi,C,aux,cusp,large,T,r,nz,k,hk.symm ▸ b,sec,l,c,R.pull k,
    pulls_lattice lat hc hc',MarkedGeneratorLaws.rail_pull hx hc hc' rail,pol,nil⟩⟩

#print axioms Sweep.unipotent
end AbsoluteHodge.Bridge.Affine.Pencil
