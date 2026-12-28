module
public import Bridge.FiberCharacter
public import Bridge.FiberTransport
public import Bridge.HodgeOrbit

/-! Dyadic finiteness for the actual étale class on a geometric fiber.
The finite set is the linear image of the twisted Plate orbit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate OAI.NumberTheory.Transcendence MumfordTate.Spec
open AbsoluteHodge.Polar

variable {K : Type} [Field K] [Algebra K Qbar] [IsAlgClosure K Qbar]
local notation "b" => algebraMap K Qbar
local notation "q" => qbarComplex.toRingHom
variable {X : SchFT K} {Y : SchFT Qbar} (g : Y.X ⟶ X.X)
    (hg : g ≫ X.π = Y.π ≫ Sp.map (algebraMap K Qbar))
    (hs : Smooth X.π) (hp : IsProjective X.π)
    (hs' : Smooth Y.π) (hp' : IsProjective Y.π)
local notation "Z" => asQP X hs hp
local notation "f" => asQPAlong b g hg hs hp hs' hp'
local notation "u" => Cell.Along.single (Sp.map b) g hg
variable (hu : (Cell.Along.single (Sp.map (algebraMap K Qbar)) g hg).IsCart) (j : ℕ)
    (ht : (Sp.map (algebraMap K Qbar)).pt (Sp.pt qbarComplex.toRingHom) = Sp.pt (arch (algebraMap K Qbar)))
local notation "m" => (2*(j:ℤ))
local notation "C" => Cell.single X
local notation "χ" => fiberCharacter two j (t := q) (s := arch b) rfl

theorem fiber_orbit_square (τ : Gal(Qbar/K))
    (x : ((Z).B (arch b) ℚ).slice m) :
    fiberMap (Z) b Y hs' hp' (f) q m 2
      (cycl₂ (absolute τ) ^ (j:ℤ) • ((Z).gact b ℚ_[2] (absolute τ)).slice m
        (Sing.inflateN ((Z).pt (arch b)) ℚ_[2] m (ExtQ.emb ℚ_[2] x))) =
      (χ) τ • (galoisAlong hu τ).pullET two m
        ((u).etLift two m ht (cellBetti X hs hp (arch b) ℚ m x)) := by
  let t := (q).comp τ.symm.toRingHom
  have e : t.comp b = arch b := RingHom.ext fun a => congrArg qbarComplex (τ.symm.commutes a)
  have ht' : (Sp.map b).pt (Sp.pt t) = Sp.pt (arch b) := by
    rw [Sp.map_pt,Sp.toRingHom_pt,e]
  rw [map_smul, fiber_character, galoisAlong_etLift hu τ two m ht ht',
    ← reverse_gact (Z) b ℚ_[2] (absolute_fixes τ) e]
  exact congrArg (fun z => cycl₂ (absolute τ) ^ (j:ℤ) • z)
    (fiberMap_transport b g hg hs hp hs' hp' (arch b) t q m 2 e ht' x)

include hs hp hs' hp' in
theorem dyadic_fiber_orbit (v : (C).HB (Sp.pt (arch b)) ℚ m)
    (hv : (C).castB (Sp.pt (arch b)) m ℚ ℂ v ∈ (C).F (arch b) m j) :
    (Set.range fun τ : Gal(Qbar/K) => (χ) τ •
      (galoisAlong hu τ).pullET two m ((u).etLift two m ht v)).Finite := by
  let x := (cellBetti X hs hp (arch b) ℚ m).symm v
  have hf := cell_finite X hs hp b j (projective_filtered_periods X hs hp b j) v hv
  unfold geometricOrbitFinite at hf
  apply (hf.image (fiberMap (Z) b Y hs' hp' (f) q m 2)).subset
  rintro _ ⟨τ,rfl⟩
  refine ⟨_,⟨⟨absolute τ,absolute_fixes τ⟩,rfl⟩,?_⟩
  have he := fiber_orbit_square g hg hs hp hs' hp' hu j ht τ x
  unfold x at he
  rw [LinearEquiv.apply_symm_apply] at he
  exact he

#check fiber_orbit_square
#check dyadic_fiber_orbit
end AbsoluteHodge.Bridge
