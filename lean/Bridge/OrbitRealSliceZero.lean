module
public import Bridge.OrbitRealLayered
public import Bridge.OrbitRealSeed
import OAI.NumberTheory.Transcendence.Geo.Betti.PathConnected

/-! Connectedness and non-emptiness along successive transverse
hyperplane cuts, including the final zero-dimensional intersection. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti WeakLefschetz

variable {K : Type} [Field K] {X Z : SchFT K} (s : K →+* ℂ)
    {I : X.X.IdealSheafData}

theorem one_cut (wl : Boundary) [IsProper X.π] [PathConnectedSpace (X.pt (Sp.pt s))]
    (sn : X.π.SNC (fun _ : Unit => I)) (aff : IsAffineOpen I.support.compl)
    {n : ℕ} (dim : ∀ x, X.π.rdim x = n) (hn : 0 < n) :
    Nonempty ((X.closedSub I).pt (Sp.pt s)) ∧
      (1 < n → PathConnectedSpace ((X.closedSub I).pt (Sp.pt s))) := by
  let f := (X.closedImm I).an (Sp.pt s)
  have van (k : ℤ) (hk : k < n) : Subsingleton (relCohom ℚ f k) := by
    have h := wl s sn () aff n dim (𝟙 X)
      (by intro x;exact iff_of_true ⟨x,rfl⟩ (fun j hj => (hj (Subsingleton.elim ..)).elim)) k hk
    simp only [id_hom,comap_id] at h; exact h
  have inj := ((relCohom_zero_iff (show (-1:ℤ) + 1 = 0 by decide)).mp (van 0 (by omega))).2
  constructor
  · by_contra he
    have e := constClass_bijective (X := X.pt (Sp.pt s)) (A := ℚ)
    exact zero_ne_one (e.injective (inj (value_ext fun x => (he ⟨x⟩).elim)))
  · intro hn'
    have surj := ((relCohom_zero_iff (show (0:ℤ) + 1 = 1 by decide)).mp (van 1 (by omega))).1
    exact (pathConnectedSpace_iff_of_bijective_pull (A := ℚ) f ⟨inj,surj⟩).mpr inferInstance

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

end AbsoluteHodge.Bridge.Disk.Layers
