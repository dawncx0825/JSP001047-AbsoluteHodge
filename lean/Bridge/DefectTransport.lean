module
public import Bridge.DefectWeyl
public import Bridge.DefectSlice

/-! Polarizing forms from a single relative embedding are parallel
on all paths, including paths with different endpoints. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1600000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Module CategoryTheory
open AbsoluteHodge.Polar
open scoped Common.Analytic

variable {R A : Type} [CommRing R] [TopologicalSpace A] {σ : Param R A}
    {a b : A} {I : Type} [Fintype I] {X : QP R}

def ambient (I : Type) [Fintype I] (r : R →+* ℂ) : (QP.ps R I).B r ℂ :=
  let g := Sch.NatHom.fs (𝟙 (PS R I)) r
  let C := (QP.ps R I).scene r
  C.per (C.dR.cl g.form g.cycle_form)

theorem ambient_eq (I : Type) [Fintype I] (r : R →+* ℂ) :
    ambient I r = ambient I (r.comp (Int.castRingHom R)) := by
  let u := 𝟙 (PS R I)
  let v := 𝟙 (PS ℤ I)
  let s := r.comp (Int.castRingHom R)
  have e : (u.fs r).ω = (v.fs s).ω := by
    funext x
    obtain ⟨j,hj⟩ := PS.Point.exists_inChart (u.app r x)
    have hz := u.holAt_spot hj
    have hw := Filter.Eventually.mono ((u.isOpen_inChart r j).mem_nhds hj)
      (fun _ h => PS.coords_spot h)
    exact (u.fs_coords hz hw).trans (v.fs_coords (r := s) (x := x) hz hw).symm
  exact congrArg ((QP.ps R I).scene r).per (DG.cl_congr ((QP.ps R I).scene r |>.dR_ext e))

private theorem ambient_int {r s : ℤ →+* ℂ} (I : Type) [Fintype I] (γ : PathQ r s) :
    (QP.ps_proj ℤ I).woven.motionQ ℂ γ (ambient I r) = ambient I s := by
  obtain rfl := Subsingleton.elim r s
  have e : γ = .refl r := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
      apply congrArg PathQ.mk
      ext1; funext x
      exact Subsingleton.elim _ _
  rw [e]
  exact DFunLike.congr_fun ((QP.ps_proj ℤ I).woven.universal.motionQ_refl ℂ r) _

theorem ambient_motion (I : Type) [Fintype I] (γ : PathQ a b) (σ : Param R A) :
    ((QP.ps_proj R I).woven.threaded σ).motionQ ℂ γ (ambient I (σ a)) =
      ambient I (σ b) := by
  let τ := σ.pre (Int.castRingHom R)
  have h := ambient_int I (γ.push τ.continuous_val)
  rw [(QP.ps_proj ℤ I).woven.motionQ_push] at h
  have e : ((QP.ps_proj R I).woven.threaded σ).motionQ ℂ γ =
      ((QP.ps_proj ℤ I).woven.threaded τ).motionQ ℂ γ := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [e,ambient_eq I (σ a),ambient_eq I (σ b)]
  exact h

variable (i : X ⟶ QP.ps R I) [Mono i.hom]
    (T : X.Threaded σ) (γ : PathQ a b)
local notation "C" => X.scene (σ a)
local notation "D" => X.scene (σ b)

theorem ambient_cup (r : R →+* ℂ) (x : (X.scene r).dR.H) :
    (X.scene r).per ((i.hom.fs r).LHom.H x) =
      bCup (X.pt r) ℂ (i.B r ℂ (ambient I r)) ((X.scene r).per x) := by
  let g := Sch.NatHom.fs (𝟙 (PS R I)) r
  let P := (QP.ps R I).scene r
  let Z := X.scene r
  let f := Z.dRPull P.toStage (i.hol_pt r).smooth
  have he : f g.form = (i.hom.fs r).form := Z.dR_ext (fs_pull r i)
  have h : Z.per (Z.dR.cl (i.hom.fs r).form (i.hom.fs r).cycle_form) =
      bPull (i.cont r) ℂ (P.per (P.dR.cl g.form g.cycle_form)) := by
    refine Eq.trans ?_ (Z.per_dRPull P.toStage (i.hol_pt r).smooth _)
    rw [DG.Hom.H_cl]
    exact congrArg Z.per (DG.cl_congr he.symm)
  rw [per_lefschetz]
  exact congrArg (fun t => bCup (X.pt r) ℂ t (Z.per x)) h

theorem weyl_motion [CompactSpace (X.space.pt (σ a))] [CompactSpace (X.space.pt (σ b))]
    {d : ℕ} (hd : X.Dim d) (x : X.B (σ a) ℂ) :
    T.motionQ ℂ γ (bettiWeyl X (σ a) (i.hom.fs (σ a)) hd x) =
      bettiWeyl X (σ b) (i.hom.fs (σ b)) hd (T.motionQ ℂ γ x) := by
  let L := (smoothPeriod X (σ b)).symm.toLinearMap ∘ₗ
    (T.motionQ_linear ℂ ℂ γ).map ∘ₗ (smoothPeriod X (σ a)).toLinearMap
  have ep (y) : (D).per (L y) = T.motionQ ℂ γ ((C).per y) :=
    (smoothPeriod X (σ b)).apply_symm_apply _
  have gr : (C).dR.H.Graded (D).dR.H L := by
    intro k u hu
    apply (D).per.deg_of₀ (D).per_bijective.injective
    rw [ep]
    exact (T.motionQ ℂ γ).deg₀ ((C).per.deg₀ hu)
  have hl (y) : L ((i.hom.fs (σ a)).LHom.H y) = (i.hom.fs (σ b)).LHom.H (L y) := by
    apply (D).per_bijective.injective
    rw [ep,ambient_cup,ambient_cup,ep,T.motionQ_bCup,
      T.motionQ_natural ((QP.ps_proj R I).woven.threaded σ) ℂ i γ, ambient_motion]
  let u := (smoothPeriod X (σ a)).symm x
  have eu : (C).per u = x := (smoothPeriod X (σ a)).apply_symm_apply x
  have he : L u = (smoothPeriod X (σ b)).symm (T.motionQ ℂ γ x) := by
    apply (smoothPeriod X (σ b)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (ep u).trans (congrArg _ eu)
  have h := harmonic_natural (i.hom.fs (σ a)) (i.hom.fs (σ b))
    (d := d) (fun y => by rw [hd.cdim]) (fun y => by rw [hd.cdim]) L gr hl u
  rw [he] at h
  exact (ep _).symm.trans (congrArg (D).per h)

theorem pairing_motion [CompactSpace (X.space.pt (σ a))] [CompactSpace (X.space.pt (σ b))]
    (h : X.Proj) {d : ℕ} (hd : X.Dim d) (p : ℤ) (x y : X.B (σ a) ℂ) :
    weylForm X (σ b) p (i.hom.fs (σ b)) h hd (T.motionQ ℂ γ x) (T.motionQ ℂ γ y) =
      weylForm X (σ a) p (i.hom.fs (σ a)) h hd x y := by
  let W := bettiWeyl X (σ a) (i.hom.fs (σ a)) hd
  change (-1:ℂ)^p * X.trace h (σ b) ℂ
    (bCup _ ℂ (T.motionQ ℂ γ x) (bettiWeyl X (σ b) (i.hom.fs (σ b)) hd (T.motionQ ℂ γ y))) =
    (-1:ℂ)^p * X.trace h (σ a) ℂ (bCup _ ℂ x (W y))
  rw [← weyl_motion i T γ hd,← T.motionQ_bCup, QP.trace_eq, QP.trace_eq]
  exact congrArg ((-1:ℂ)^p * ·) (T.classic_motionQ (M := ℂ) hd γ _)

end AbsoluteHodge.Bridge.Disk
