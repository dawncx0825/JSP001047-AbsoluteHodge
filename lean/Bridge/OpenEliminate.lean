module
public import Bridge.OpenAxis

/-! Remove all entries meeting the next axis at once. The cochain
lift need not commute with the vertical differential. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell
set_option maxHeartbeats 1600000
variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
    {X : Cube ι ⥤ C} {P : Cᵒᵖ ⥤ Cx} {n m : ℤ}

theorem by_axis {x : T X P m} (h : m + 1 = n) (i : ι)
    (z : ∀ a : Cube ι, i ∈ a.unop → ∀ q, x.val a q = 0)
    (a : Cube ι) (ha : i ∈ a.unop) (q : ℤ) :
    ∃ (b : Cube ι) (hi : i ∉ b.unop) (e : more b i = a),
      (((Cube.cell X).coh P).d h x).val (more b i) q =
        Cube.sign (more b i) i • res X P b i q (x.val b q) := by
  have e : more (Cube.erase a i) i = a := congrArg op (Finset.insert_erase ha)
  exact ⟨Cube.erase a i,Finset.notMem_erase _ _,e,differential h x (Cube.erase a i) i (Finset.notMem_erase _ _) z q⟩

theorem lift_one (lift : CanLift X P) {S : Finset ι} {x : T X P m}
    (h : m + 1 = n) (hx : Clear S x) (hd : Ambient (((Cube.cell X).coh P).d h x))
    {i : ι} (hi : i ∉ S) (a : Cube ι) (q : ℤ) :
    ∃ y : E X P a q,
      (↑a.unop.card + q ≠ m-1 → y = 0) ∧
      (i ∈ a.unop → y = 0) ∧ ((∃ j ∈ S, j ∈ a.unop) → y = 0) ∧
      (i ∉ a.unop → Cube.sign (more a i) i • res X P a i q y = x.val (more a i) q) ∧
      (∀ j ∈ S, j ∉ a.unop → res X P a j q y = 0) := by
  by_cases ha : i ∈ a.unop
  · exact ⟨0,fun _ => rfl,fun _ => rfl,fun _ => rfl,
      fun z => (z ha).elim,fun _ _ _ => map_zero _⟩
  by_cases hz : x.val (more a i) q = 0
  · exact ⟨0,fun _ => rfl,fun _ => rfl,fun _ => rfl,
      fun _ => by rw [map_zero,smul_zero,hz],fun _ _ _ => map_zero _⟩
  obtain ⟨u,hu,gu⟩ := lift a i ha q (x.val (more a i) q) S hi (by
    intro j hj hja
    exact vanishes h hx hd _ _ hj (fun ht =>
      (Finset.mem_insert.mp ht).elim (fun e => hi (e ▸ hj)) hja))
  refine ⟨Cube.sign (more a i) i • u,?_,fun e => (ha e).elim,?_,?_,?_⟩
  · intro e
    apply (hz (x.supp _ _ ?_)).elim
    change ↑(insert i a.unop).card + q ≠ m
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    omega
  · rintro ⟨j,hj,hja⟩
    exact (hz (hx (more a i) ⟨j,hj,Finset.mem_insert_of_mem hja⟩ q)).elim
  · intro _
    rw [map_zsmul,smul_smul,Cube.sign_sq,one_smul,hu]
  · intro j hj hja
    rw [map_zsmul,gu j hj hja,smul_zero]

theorem add_axis (lift : CanLift X P) {S : Finset ι} {x : T X P m}
    (h : m + 1 = n) (hx : Clear S x) (hd : Ambient (((Cube.cell X).coh P).d h x))
    {i : ι} (hi : i ∉ S) :
    ∃ y : T X P (m-1), Clear (insert i S)
      (x - ((Cube.cell X).coh P).d (sub_add_cancel m 1) y) := by
  choose z hz using lift_one lift h hx hd hi
  let y : T X P (m-1) := ⟨z,fun a q => (hz a q).1⟩
  have yi : ∀ a : Cube ι, i ∈ a.unop → ∀ q, y.val a q = 0 :=
    fun a ha q => (hz a q).2.1 ha
  have ys : Clear S y := fun a ha q => (hz a q).2.2.1 ha
  refine ⟨y,?_⟩
  rintro a ⟨j,hj,hja⟩ q
  rw [Cell.val_sub,sub_eq_zero]
  rcases Finset.mem_insert.mp hj with rfl | hj
  · obtain ⟨b,hb,rfl,e⟩ := by_axis (sub_add_cancel m 1) _ yi a hja q
    exact ((hz b q).2.2.2.1 hb).symm.trans e.symm
  · obtain ⟨b,hb,rfl,e⟩ := by_axis (x := y) (sub_add_cancel m 1) j
      (fun a ha => ys a ⟨j,hj,ha⟩) a hja q
    have zero : res X P b j q (y.val b q) = 0 := (hz b q).2.2.2.2 j hj hb
    rw [e,zero,smul_zero,hx _ ⟨j,hj,hja⟩]

theorem clear_set (lift : CanLift X P) {x : T X P m} (h : m + 1 = n)
    (hd : Ambient (((Cube.cell X).coh P).d h x)) (S : Finset ι) :
    ∃ y : T X P (m-1), Clear S (x - ((Cube.cell X).coh P).d (sub_add_cancel m 1) y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ ⟨_,e,_⟩ => (Finset.notMem_empty _ e).elim⟩
  | @insert i S hi ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := add_axis lift h hu (by rw [map_sub,Cx.d_d,sub_zero];exact hd) hi
    refine ⟨u+v,?_⟩
    rw [map_add,← sub_sub]
    exact hv

theorem eliminate (lift : CanLift X P) {x : T X P m} (h : m + 1 = n)
    (hd : Ambient (((Cube.cell X).coh P).d h x)) :
    ∃ y : T X P (m-1), Ambient (x - ((Cube.cell X).coh P).d (sub_add_cancel m 1) y) := by
  obtain ⟨y,hy⟩ := clear_set lift h hd Finset.univ
  exact ⟨y,fun a ⟨i,hi⟩ => hy a ⟨i,Finset.mem_univ _,hi⟩⟩

#print axioms eliminate
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
