module
public import Bridge.GateMember
public import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle
open Betti
variable {R : Type} [CommRing R] {X Z : SchFT R} (s : R →+* ℂ)
    {I : X.X.IdealSheafData}

theorem one_cut [IsProper X.π] [PathConnectedSpace (X.pt (Sp.pt s))]
    (sn : X.π.SNC (fun _ : Unit => I)) (aff : IsAffineOpen I.support.compl)
    {n : ℕ} (dim : ∀ x, X.π.rdim x = n) (hn : 0 < n) :
    Nonempty ((X.closedSub I).pt (Sp.pt s)) ∧
      (1 < n → PathConnectedSpace ((X.closedSub I).pt (Sp.pt s))) := by
  let b := X.cart (Sp.map s)
  let c := b.closedSub (I.comap b.hom) I rfl
  let t := RingHom.id ℂ
  have q : (Sp.map s).pt (Sp.pt t) = Sp.pt s := by rw [Sp.map_pt,Sp.toRingHom_pt];rfl
  have h := b.isHomeomorph_an q
  have := h.homeomorph.symm.surjective.pathConnectedSpace h.homeomorph.symm.continuous
  have := sn.smooth
  have : IsProper (X.baseChange (Sp.map s)).π :=
    MorphismProperty.of_isPullback (P := @IsProper) b.pb inferInstance
  have : IsAffineHom b.hom :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) b.pb.flip inferInstance
  have ha : IsAffineOpen (I.comap b.hom).support.compl := by
    rw [support_comap];exact aff.preimage _
  obtain ⟨ne,con⟩ := Disk.Layers.one_cut t WeakLefschetz.Boundary.assembled
    (sn.baseChange b.pb) ha (fun y => (Scheme.Hom.rdim_baseChange b.pb y).trans (dim _)) hn
  have f := c.isHomeomorph_an q
  exact ⟨ne.map (c.an q),fun k => by have := con k;exact f.surjective.pathConnectedSpace f.continuous⟩

theorem ker_cut (z : Z ⟶ X) [IsClosedImmersion z.hom] (J : X.X.IdealSheafData) :
    (Z.closedImm (J.comap z.hom) ≫ z).hom.ker = z.hom.ker ⊔ J := by
  let j := Z.closedImm (J.comap z.hom)
  let Y := X.closedSub (z.hom.ker ⊔ J)
  let y := X.closedImm (z.hom.ker ⊔ J)
  refine le_antisymm ?_ (sup_le (Scheme.Hom.le_ker_comp j.hom z.hom) ?_)
  · have a : z.hom.ker ≤ y.hom.ker := by unfold y;rw [ker_closedImm];exact le_sup_left
    let b : Y ⟶ Z := ⟨IsClosedImmersion.lift z.hom y.hom a,by
      rw [← z.over,IsClosedImmersion.lift_fac_assoc,y.over]⟩
    have e : b ≫ z = y := Hom.ext (IsClosedImmersion.lift_fac ..)
    have h : J.comap z.hom ≤ b.hom.ker := by
      rw [← le_map_iff_comap_le,← Scheme.Hom.ker_comp,← comp_hom,e]
      unfold y
      rw [ker_closedImm]
      exact le_sup_right
    let c := b.closedLift _ h
    have eq : c ≫ j ≫ z = y := by rw [← Category.assoc];exact (congrArg (· ≫ z) (b.closedLift_imm ..)).trans e
    exact (Scheme.Hom.le_ker_comp c.hom (j ≫ z).hom).trans (by
      rw [← comp_hom,eq];exact (X.ker_closedImm _).le)
  · rw [comp_hom,Scheme.Hom.ker_comp,le_map_iff_comap_le,ker_closedImm]


#print axioms one_cut
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
