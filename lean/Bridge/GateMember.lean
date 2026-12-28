module
public import Bridge.GateSeparate
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [Field K]
open Betti
variable [Algebra ℚ K] (s : K →+* ℂ) (M : AffineCompactification K)
    [PathConnectedSpace (M.U.pt (Sp.pt s))]

/-- At every sufficiently high degree, the chosen moving member has
a pair of algebraic restrictions which agree on all ambient classes
and differ on its middle cohomology. -/
theorem member {a : ℕ} (ha : 0 < a) (dim : M.d = 2*a)
    {L : (ambient M).X.Line} (amp : L.IsVeryAmple (ambient M).π) :
    ∀ᶠ n : ℕ in atTop, ∃ (g : (ambient M).X.Raw) (I : (ambient M).X.IdealSheafData),
      (L^n).Reg g ∧ (∀ x, I.stalk x = Ideal.span {g x}) ∧
      (ambient M).π.SNC (Option.elim · I (boundary M)) ∧
      ∃ (Z : SchFT K) (i j : Z ⟶ (ambient M).closedSub I),
        Smooth Z.π ∧ IsProjective Z.π ∧ PathConnectedSpace (Z.pt (Sp.pt s)) ∧
        (∀ x, Z.π.rdim x = a) ∧
        ((((ambient M).closedImm I).an (Sp.pt s)).comp (i.an (Sp.pt s))).Homotopic
          ((((ambient M).closedImm I).an (Sp.pt s)).comp (j.an (Sp.pt s))) ∧
        pullH ℚ (i.an (Sp.pt s)) M.d ≠ pullH ℚ (j.an (Sp.pt s)) M.d := by
  filter_upwards [cylinder s M ha dim amp] with n h
  obtain ⟨g,I,C,reg,st,sn,one,two,test⟩ := h
  let c := (ambient M).closedImm I
  have cut : Scheme.Hom.IsHypersurface c.hom g :=
    ⟨inferInstance,by rw [show c = (ambient M).closedImm I from rfl,ker_closedImm];exact st⟩
  obtain ⟨i,hi⟩ := level_inside cut C.z (levelOne M.bar) one
  obtain ⟨j,hj⟩ := level_inside cut C.z (levelTwo M.bar) two
  obtain ⟨k,hk⟩ := level_inside cut C.w (levelOne M.bar) test
  have small : (ambient M).π.SNC (fun _ : Unit => I) :=
    sn.restrict (e := fun _ => none) (Function.injective_of_subsingleton _)
  have : Smooth ((ambient M).closedSub I).π := (snc_closedSub small ()).smooth
  have := M.projective
  have := C.clZ
  have := C.clW
  have := C.smP
  have := C.smW
  have := C.smZ
  have := C.meet
  have pr : IsProjective C.Z.π := by
    rw [← C.z.over];exact IsProjective.comp_isClosedImmersion ..
  have := IsProjective.isProper C.Z.π
  refine ⟨g,I,reg,st,sn,C.Z,i,j,C.smZ,pr,C.conn,C.dz,?_⟩
  apply distinguish (Sp.pt s) C.z C.w C.u C.v C.pb c i j k hi hj hk _ C.dz C.dw C.dp
  · omega
  · intro y
    have h := pureDim_closedSub small () (dimension M) y
    change ((ambient M).closedSub I).π.rdim y = M.d+1-1 at h
    omega

#print axioms member
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
