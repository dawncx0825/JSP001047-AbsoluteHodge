module
public import Geometry.Fiber
public import Bridge.Unconditional

/-! Change of the chosen complex embedding on a geometric étale fiber. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MumfordTate.Spec Cell Cell.Along

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {s : K →+* ℂ} {t : L →+* ℂ} {A : Cell (SchFT K)} {D : Cell (SchFT L)}
    {u : D.Along A (Sp.map (algebraMap K L))}

/-- Pullback along an automorphism of the geometric fiber changes the
complex embedding by precomposition with the inverse automorphism. -/
theorem galoisAlong_etLift (hu : u.IsCart) (τ : Gal(L/K)) (p : Nat.Primes) (i : ℤ)
    (ht : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s)
    (ht' : (Sp.map (algebraMap K L)).pt (Sp.pt (t.comp τ.symm.toRingHom)) = Sp.pt s)
    (v : A.HB (Sp.pt s) ℚ i) :
    (galoisAlong hu τ).pullET p i (u.etLift p i ht v) = u.etLift p i ht' v := by
  let : ArtinKit := ArtinKit.assembled
  have sq : Sp.map τ.toRingHom ≫ Sp.map (algebraMap K L) = Sp.map (algebraMap K L) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have htau : (Sp.map τ.toRingHom).pt (Sp.pt (t.comp τ.symm.toRingHom)) = Sp.pt t := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun a => congrArg t (τ.symm_apply_apply a))
  have fac : (galoisAlong hu τ).comp' u _ sq = u := hu.act_fac _ sq
  calc
    _ = ((galoisAlong hu τ).comp' u _ sq).etLift p i (pt_comp' htau ht sq) v := by
      rw [etLift_apply, etLift_apply, pullB_comp' _ _ htau ht,
        Cell.Along.BET_pullB (galoisAlong hu τ)]
    _ = _ := by rw [fac]

end AbsoluteHodge.Bridge
