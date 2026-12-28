module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CompactPrint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.LocalMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta

/-! The lowest weight part of the cohomology of the interior is
in the image of its compactification. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic

theorem lift_lowest_weight (K : SNC ℂ) (n : ℤ) (x : K.U.B (.id ℂ) ℂ)
    (dx : (K.U.B (.id ℂ) ℂ).Deg n x) (hx : x ∈ (K.U.MH (.id ℂ)).W n) :
    ∃ w : K.X.B (.id ℂ) ℂ, K.j.B (.id ℂ) ℂ w = x := by
  change x ∈ ((Dia.of K).inside.MH (.id ℂ)).W n at hx
  rw [Dia.MH_inside₀, Dia.compactMH_eq] at hx
  obtain ⟨a,ca,ha,_,h⟩ := (Dia.of K).compactPrint_vivid.lift_w dx hx
  rw [sub_self] at ha
  change a ∈ (K.D.W .analytic 0).RΓ at ha
  rw [Boundary.W_zero, Sheaf.Sub.RΓ_range] at ha
  let f := K.D.formsIncl (Boundary.none K.X) .analytic (K.D.mapsTo_none _)
  obtain ⟨b,hb⟩ := DG.Hom.mem_range.mp ha
  have inj : Function.Injective f.RΓ := (K.D.formsIncl_injective _ _ _).RΓ
  have cb := f.RΓ.cycle_of inj (x := b) (hb.symm ▸ ca)
  let L := SNC.pure K.X K.proj
  let u : K ⟶ L := SNC.toPure K.proj (𝟙 K.X)
  let z : (Dia.of L).ev HolLog := DG.cl _ b cb
  have eu : HolLog.pull u = f.RΓ := by
    unfold f
    erw [Boundary.formsIncl, Sheaf.Map.RΓ_rebase]
    rfl
  refine ⟨(Dia.of L).holLogPer z, ?_⟩
  have e := Dia.holLogPer_natural (Dia.ofHom u) z
  unfold z at e
  erw [Dia.ev_ofHom, eu, DG.Hom.H_cl] at e
  rw [← h]
  exact e.symm.trans (by cases hb; rfl)



/-- Every complex Betti class on a projective test object coming from
the interior is already the pullback of a class on the compactification. -/
theorem compact_preimage_complex (K : SNC ℂ) {V : QP ℂ} (hV : V.Proj) (g : V ⟶ K.U)
    (n : ℤ) (x : V.B (.id ℂ) ℂ) (dx : (V.B (.id ℂ) ℂ).Deg n x)
    (w : K.U.B (.id ℂ) ℂ) (e : g.B (.id ℂ) ℂ w = x) :
    ∃ y : K.X.B (.id ℂ) ℂ, (g ≫ K.j).B (.id ℂ) ℂ y = x := by
  have hw : g.B (.id ℂ) ℂ w ∈ (V.MH (.id ℂ)).W n := e.symm ▸ V.MH_projBound _ hV le_rfl dx
  obtain ⟨b,hb,he⟩ := ((Dia.ofHom g).MH_strict (.id ℂ)).lifts_w n w hw
  let b' := (K.U.B (.id ℂ) ℂ).part n b
  have h' : b' ∈ (K.U.MH (.id ℂ)).W n := DG.Sub.part_mem _ hb n
  obtain ⟨y,hy⟩ := lift_lowest_weight K n b' (DG.deg_part ..) h'
  refine ⟨y, ?_⟩
  rw [← QP.Hom.B_B,hy]
  exact ((g.B (.id ℂ) ℂ).part_apply₀ n b).symm.trans
    ((congrArg ((V.B (.id ℂ) ℂ).part n) (he.trans e)).trans dx.eq)

end AbsoluteHodge.Bridge
