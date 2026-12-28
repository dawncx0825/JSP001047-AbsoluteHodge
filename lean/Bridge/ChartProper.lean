module
public import Bridge.ChartSmooth
public import Bridge.ChartGraph
import OAI.NumberTheory.Transcendence.Geo.An.Proper
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies IteratedPeriods
set_option maxHeartbeats 1400000
variable {W : Hall} {M : AffineCompactification W.A}
    {L : (ambient M).X.Line} {d : Option ι → (ambient M).X.Raw}
local notation "X₁" => ambient M
local notation "c₁" => SFT.cart (X₁) (Sp.map W.a.toRingHom)
local notation "Z₁" => SFT.baseChange (X₁) (Sp.map W.a.toRingHom)
local notation "d₁" => fun i => Scheme.Hom.rawMap (SFT.Cart.hom (c₁)) (d i)

theorem closed_zero {L : Y.X.Line} {d : ι → Y.X.Raw} (reg : ∀ i, L.Reg (d i)) :
    IsClosed {p : Y.ratPt × (ι → ℂ) | (∑ i, p.2 i * p.1.val.eval (d i)) = 0} := by
  obtain ⟨Z,i,h⟩ := (reg_total reg).exists_isHypersurface
  have := h.closed
  have eq : {p : Y.ratPt × (ι → ℂ) | (∑ i, p.2 i * p.1.val.eval (d i)) = 0} =
      (fun p => (pair Y ι p).val) ⁻¹' range (i.pt : Z.pt ℂ → _) := by
    apply Set.ext
    rintro ⟨x,v⟩
    refine Iff.trans ?_ (h.mem_range_pt_iff ((pair Y ι (x,v)).val)).symm
    exact iff_of_eq (congrArg (fun t : ℂ => t = 0) (pair_eval d x v).symm)
  rw [eq]
  exact i.isClosedEmbedding_pt.isClosed_range.preimage
    (continuous_subtype_val.comp (pair Y ι).continuous)

def liftAmbient (W : Hall) (M : AffineCompactification W.A) :
    (ambient M).pt (W.seat W.a) ≃ₜ ((ambient M).baseChange (Sp.map W.a.toRingHom)).ratPt :=
  (((ambient M).cart (Sp.map W.a.toRingHom)).pb.anHomeomorph (show (Sp.map W.a.toRingHom).pt (Sp.pt (.id ℂ)) = Sp.pt W.a.toRingHom by
    rw [Sp.map_pt,Sp.toRingHom_pt];rfl)).symm

theorem eval_base (x : (X₁).pt (W.seat W.a)) (a : (X₁).X.Raw) :
    (liftAmbient W M x).val.eval ((c₁).hom.rawMap a) = x.val.eval a := by
  rw [← Scheme.pt.eval_pt,show (c₁).hom.pt (liftAmbient W M x).val = x.val from
    congrArg Subtype.val ((liftAmbient W M).symm_apply_apply x)]

theorem proper (S : System (X₁) L d) [IsProper (ambient M).π] :
    IsProperMap (fun z : cone W M d => z.val.2) := by
  have : CompactSpace ((X₁).pt (W.seat W.a)) :=
    (X₁).π.compactSpace_an _
  have e : cone W M d = (fun p => (liftAmbient W M p.1,component p.2)) ⁻¹'
      {p : (Z₁).ratPt × (Option ι → ℂ) | (∑ i, p.2 i * p.1.val.eval ((d₁) i)) = 0} := by
    ext p
    refine iff_of_eq (congrArg (fun t : ℂ => t = 0) ?_)
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (component p.2 j * ·) (eval_base p.1 (d j)).symm
  have closed : IsClosed (cone W M d) := by
    rw [e]
    refine (closed_zero (Y := Z₁) (d := d₁)
      (fun i => (S.reg i).pull (c₁).hom)).preimage
      (((liftAmbient W M).continuous.comp continuous_fst).prodMk (continuous_pi ?_))
    rintro (_|i)
    · exact continuous_snd.snd
    · exact (continuous_apply i).comp continuous_snd.fst
  exact isProperMap_snd_of_compactSpace.comp closed.isClosedEmbedding_subtypeVal.isProperMap

#print axioms proper
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
