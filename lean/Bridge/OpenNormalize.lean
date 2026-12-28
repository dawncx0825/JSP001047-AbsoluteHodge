module
public import Bridge.OpenEliminate
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-! Normalize the filtered representative, then normalize its homology
to the given ambient cocycle. Both normalizations preserve the actual
cohomology class, not just its restriction to the ambient variety. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell
set_option maxHeartbeats 1800000
variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
    {X : Cube ι ⥤ C} {P Q : Cᵒᵖ ⥤ Cx} {n : ℤ}

theorem Ambient.map {x : T X P n} (hx : Ambient x) (τ : Cx.NatX P Q) :
    Ambient (((Cube.cell X).cohNat τ).f n x) := by
  intro a ha q
  rw [Cell.val_cohNat,hx a ha q,map_zero]

theorem Ambient.sub {x y : T X P n} (hx : Ambient x) (hy : Ambient y) :
    Ambient (x-y) := by
  intro a ha q
  rw [Cell.val_sub,hx a ha q,hy a ha q,sub_zero]

theorem normalize (lift : CanLift X P) (w : ((Cube.cell X).coh P).H n) :
    ∃ z : T X P n, Ambient z ∧ ((Cube.cell X).coh P).Cycle z ∧
      ((Cube.cell X).coh P).cl z = w := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj w
  obtain ⟨y,hy⟩ := eliminate lift (x := x) rfl (by
    rw [hx.d_zero rfl]
    exact fun _ _ _ => rfl)
  exact ⟨_,hy,hx.sub (Cx.cycle_d _ _),by rw [Cx.cl_sub hx (Cx.cycle_d _ _),Cx.cl_d,sub_zero]⟩

theorem normalize_pair (lift : CanLift X P) (other : CanLift X Q)
    (τ : Cx.NatX P Q) {w : ((Cube.cell X).coh P).H n} {x : T X Q n}
    (a : Ambient x) (hx : ((Cube.cell X).coh Q).Cycle x)
    (e : ((Cube.cell X).coh Q).cl x = ((Cube.cell X).cohNat τ).H n w) :
    ∃ (z : T X P n) (y : T X Q (n-1)), Ambient z ∧ Ambient y ∧
      ((Cube.cell X).coh Q).d (sub_add_cancel n 1) y = ((Cube.cell X).cohNat τ).f n z - x := by
  obtain ⟨z,az,hz,rfl⟩ := normalize lift w
  rw [Cx.Hom.H_cl _ hz] at e
  obtain ⟨u,hu⟩ := (Cx.cl_eq_cl (hz.map _) hx).mp e.symm
  obtain ⟨v,hv⟩ := eliminate other (x := u) (sub_add_cancel n 1)
    (by rw [hu]; exact (az.map τ).sub a)
  exact ⟨z,_,az,hv,by rw [map_sub,Cx.d_d,sub_zero,hu]⟩

theorem at_origin {x : T X P (n-1)} :
    (((Cube.cell X).coh P).d (sub_add_cancel n 1) x).val Cube.empty n =
      (P.obj (op (X.obj Cube.empty))).d (sub_add_cancel n 1) (x.val Cube.empty (n-1)) := by
  rw [Cell.val_d]
  simp [Cube.empty]

theorem restrict_zero {x : T X P (n-1)} (a : Ambient x)
    (b : Ambient (((Cube.cell X).coh P).d (sub_add_cancel n 1) x)) (i : ι) :
    res X P Cube.empty i (n-1) (x.val Cube.empty (n-1)) = 0 := by
  exact vanishes (S := {i}) (sub_add_cancel n 1)
    (fun u ⟨j,_,e⟩ => a u ⟨j,e⟩) b _ _ (Finset.mem_singleton_self _) (Finset.notMem_empty _)

#print axioms normalize_pair
#print axioms restrict_zero
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
