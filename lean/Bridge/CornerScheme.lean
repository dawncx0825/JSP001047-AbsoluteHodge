module
public import Bridge.SeedCornerRel
public import OAI.NumberTheory.Transcendence.Geo.Point.SupportInf
public import OAI.NumberTheory.Transcendence.Geo.PD.TopPair

/-! Scheme representatives for both pairs in the corner comparison.
The base ring may have nilpotents. We retain the scheme image of the
zero section in the target, and that of its boundary in the edge. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory Limits Set SFT Topology
open OAI.NumberTheory.Transcendence Betti
open Scheme.IdealSheafData
set_option maxHeartbeats 1300000

section
variable {A : Type} [CommRing A] {X Y Z : SchFT A}

theorem closed_image (s : (Sp A).pt ℂ) (U : Z.X.Opens) :
    range ((Z.closedImm (vanishingIdeal U.compl)).an s) = Z.anSet s (U : Set _)ᶜ := by
  apply SFT.Hom.range_an_eq
  rw [SFT.closedImm_hom,range_subschemeι,coe_support_vanishingIdeal]
  rfl

theorem union_image (s : (Sp A).pt ℂ) (a : X ⟶ Z) (b : Y ⟶ Z)
    [IsClosedImmersion a.hom] [IsClosedImmersion b.hom] :
    range ((Z.closedImm (a.hom.ker ⊓ b.hom.ker)).an s) =
      range (a.an s) ∪ range (b.an s) := by
  rw [SFT.Hom.range_an,SFT.closedImm_hom,range_subschemeι,support_inf,
    SFT.Hom.range_an,SFT.Hom.range_an]
  have ha := a.hom.support_ker
  have hb := b.hom.support_ker
  rw [a.hom.isClosedMap.isClosed_range.closure_eq] at ha
  rw [b.hom.isClosedMap.isClosed_range.closure_eq] at hb
  rw [← ha,← hb]
  rfl

end

variable {A : Type} [CommRing A] (F : Fiber A)
abbrev bdryAlg := F.X.closedImm (vanishingIdeal F.U.compl)
abbrev asideAux := F.total.closedImm (vanishingIdeal F.away.compl)
abbrev asideIdeal := (F.bdryAlg ≫ F.atZero).hom.ker ⊓ F.asideAux.hom.ker
abbrev specialIdeal := F.atZero.hom.ker ⊓ F.asideIdeal
abbrev asideAlg := F.total.closedImm F.asideIdeal
abbrev specialAlg := F.total.closedImm F.specialIdeal
abbrev edgeAlg := F.total.closedIncl (show F.specialIdeal ≤ F.asideIdeal from inf_le_right)
abbrev pointAlg := F.atZero.closedLift F.specialIdeal inf_le_left
abbrev markAlg := (F.bdryAlg ≫ F.atZero).closedLift F.asideIdeal inf_le_left

theorem edge_imm : F.edgeAlg ≫ F.specialAlg = F.asideAlg := SFT.closedIncl_imm ..
theorem point_imm : F.pointAlg ≫ F.specialAlg = F.atZero := SFT.Hom.closedLift_imm ..
theorem mark_imm : F.markAlg ≫ F.asideAlg = F.bdryAlg ≫ F.atZero := SFT.Hom.closedLift_imm ..

theorem corner_comm : F.bdryAlg ≫ F.pointAlg = F.markAlg ≫ F.edgeAlg := by
  rw [← cancel_mono F.specialAlg,Category.assoc,F.point_imm,Category.assoc,F.edge_imm,F.mark_imm]

theorem bdry_image : range (F.bdryAlg.an F.s) = F.bdry := closed_image (Z := F.X) F.s F.U

theorem aside_image : range (F.asideAlg.an F.s) = F.aside := by
  have : IsClosedImmersion (F.bdryAlg ≫ F.atZero).hom := by rw [SFT.comp_hom];infer_instance
  have e : range (F.asideAux.an F.s) = F.aside := closed_image (Z := F.total) F.s F.away
  rw [asideAlg,asideIdeal,union_image,e,SFT.comp_an]
  refine Set.Subset.antisymm (union_subset ?_ (subset_refl _)) subset_union_right
  rintro _ ⟨x,rfl⟩
  exact (F.corner.edge _).mpr (F.bdry_image.le (mem_range_self x))

theorem special_image : range (F.specialAlg.an F.s) = F.special := by
  have e := union_image F.s F.atZero F.asideAlg
  rw [show F.asideAlg.hom.ker = F.asideIdeal from F.total.ker_closedImm _,F.aside_image] at e
  refine e.trans (Set.Subset.antisymm (union_subset ?_ F.corner.inside) ?_)
  · rintro _ ⟨x,rfl⟩
    exact F.corner.hits x
  · intro z hz
    exact (F.corner.cover z hz).symm

abbrev bdryRep := subRep (F.bdryAlg.an F.s) F.bdry F.bdry_image
abbrev asideRep := subRep (F.asideAlg.an F.s) F.aside F.aside_image
abbrev specialRep := subRep (F.specialAlg.an F.s) F.special F.special_image

theorem edge_rep :
    F.specialRep.comp (F.edgeAlg.an F.s) = (subIncl F.corner.inside).comp F.asideRep := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  have e : (F.edgeAlg ≫ F.specialAlg).an F.s = F.asideAlg.an F.s :=
    congrArg (fun f => SFT.Hom.an f F.s) F.edge_imm
  rw [SFT.comp_an] at e
  exact DFunLike.congr_fun e x

theorem point_rep :
    F.specialRep.comp (F.pointAlg.an F.s) = F.corner.point := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  have e : (F.pointAlg ≫ F.specialAlg).an F.s = F.atZero.an F.s :=
    congrArg (fun f => SFT.Hom.an f F.s) F.point_imm
  rw [SFT.comp_an] at e
  exact DFunLike.congr_fun e x

def cornerHomeo : RelHomeo (F.edgeAlg.an F.s) (subIncl F.corner.inside) where
  amb := (F.specialAlg.isEmbedding_an F.s).toHomeomorph.trans (Homeomorph.setCongr F.special_image)
  sub := (F.asideAlg.isEmbedding_an F.s).toHomeomorph.trans (Homeomorph.setCongr F.aside_image)
  sq := F.edge_rep

def bdryHomeo : RelHomeo (F.bdryAlg.an F.s) (subVal F.bdry) where
  amb := Homeomorph.refl _
  sub := (F.bdryAlg.isEmbedding_an F.s).toHomeomorph.trans (Homeomorph.setCongr F.bdry_image)
  sq := rfl

variable (R : Type) [CommRing R] (i : ℤ)

theorem read_algebraic (x : relCohom R (subIncl F.corner.inside) i) :
    relPullH R _ _ _ _ (SFT.an_comm F.s F.corner_comm) i (F.cornerHomeo.pull R i x) =
      F.bdryHomeo.pull R i (F.corner.read R i x) := by
  exact RelHomeo.relPullH_pull R F.bdryHomeo F.cornerHomeo
    (show Function.Injective (subIncl F.corner.inside) from fun _ _ h =>
      Subtype.ext (congrArg (fun z : F.special => z.val) h))
    (SFT.an_comm F.s F.corner_comm) (u := F.corner.point) (v := F.corner.mark) rfl F.point_rep x

theorem bdry_read (x : relCohom R (subIncl F.corner.inside) i) :
    relPullH R _ _ _ _ (SFT.an_comm F.s F.corner_comm) i (F.cornerHomeo.pull R i x) =
      subEquiv R (F.bdryAlg.an F.s) F.bdry (F.bdryAlg.isEmbedding_an F.s)
        F.bdry_image i (F.corner.read R i x) :=
  F.read_algebraic R i x

open Cell
abbrev cornerCell := pairMap F.bdryAlg F.edgeAlg F.markAlg F.pointAlg F.corner_comm.symm

theorem corner_cell_read (x : relCohom R (subIncl F.corner.inside) i) :
    pullB F.s R i F.cornerCell (relB F.s R F.cornerHomeo i x) =
      relB F.s R F.bdryHomeo i (F.corner.read R i x) := by
  exact pullB_relB F.s R F.bdryHomeo F.cornerHomeo
    (show Function.Injective (subIncl F.corner.inside) from fun _ _ h =>
      Subtype.ext (congrArg (fun z : F.special => z.val) h))
    F.corner_comm.symm (u := F.corner.point) (v := F.corner.mark) rfl F.point_rep x

#print axioms corner_cell_read
#print axioms corner_comm
#print axioms bdry_read
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
