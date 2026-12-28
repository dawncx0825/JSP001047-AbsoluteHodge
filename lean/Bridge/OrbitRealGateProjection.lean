module
public import Bridge.OrbitRealSupply

/-! A projection from the actual middle Betti cohomology at the gate
to the primitive marked vector space. Ambient restrictions are its full kernel. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Projection.Detector
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H} {p : ℕ} [Fact p.Prime]
    {J : Type} [DecidableEq J] [Fintype J]
    {q : ℤ} {R : HodgeSystem p C.W J}
    {S : Type} [TopologicalSpace S] {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    {M : G.Frame K} {b : ∀ s, M.g (C.W.seat (l s)) = g s}
    {m : Marking C.W J (single M.main) F.r}
    {t : S} {e : C.W.loc C.W.zero = l t} {Z : SchFT H.A}
    (D : Detector M b m e Z R q)

def toMarks (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    (m : Marking C.W J (single M.main) F.r) (e : C.W.loc C.W.zero = l t) :
    cohom ℚ (G.Y (g t)) F.r →ₗ[ℚ] (J × Unit → ℚ) :=
  let d := LinearEquiv.ofBijective _ ((tame M.slice b).decode_bijective (tame_homeo M.slice b t) m e)
  (LinearMap.funLeft ℚ ℚ (@Prod.fst J Unit)).comp d.symm.toLinearMap

theorem read_toMarks (x : cohom ℚ (G.Y (g t)) F.r) :
    vanishing M.slice b m (.id (R.tensor (HodgeSystem.tate p C.W q))) e (toMarks M b m e x) = x := by
  let f := HodgeSystem.Map.id (R.tensor (HodgeSystem.tate p C.W q))
  let d := LinearEquiv.ofBijective _ ((tame M.slice b).decode_bijective (tame_homeo M.slice b t) m e)
  have nv : narrow f *ᵥ toMarks M b m e x = d.symm x := by
    funext j
    change ((1 : Matrix (J × Unit) (J × Unit) ℚ) *ᵥ toMarks M b m e x) (j,()) = _
    rw [one_mulVec]
    rfl
  change vanishing M.slice b m f e (toMarks M b m e x) = x
  simp only [vanishing,readout,LinearMap.comp_apply,mulVecLin_apply,nv]
  exact d.apply_symm_apply _

def project : cohom ℚ (G.Y (g t)) F.r →ₗ[ℚ] (Fin D.n → ℚ) :=
  D.u.β.mulVecLin.comp (toMarks M b m e)

theorem projected (x : cohom ℚ (G.Y (g t)) F.r) :
    D.project x = 0 ↔ ∃ w, pullH ℚ (subVal (G.Y (g t))) F.r w = x := by
  rw [project,LinearMap.comp_apply,mulVecLin_apply,D.ker,read_toMarks]

theorem projected_ambient (onto : Function.Surjective (pullH ℚ (G.p.an ratCx) F.r))
    (x : cohom ℚ (G.Y (g t)) F.r) :
    D.project x = 0 ↔ ∃ w, pullH ℚ ((G.p.an ratCx).comp (subVal (G.Y (g t)))) F.r w = x := by
  rw [D.projected]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := onto z
    exact ⟨w,(pullH_comp_apply ..).trans hz⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,(pullH_comp_apply ..).symm.trans hw⟩

end AbsoluteHodge.Bridge.Disk.Projection.Detector
