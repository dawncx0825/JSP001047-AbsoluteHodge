module
public import Bridge.OrbitRealPrepare
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Map

/-! Two disjoint sections of a smooth curve may be combined into one
SNC divisor. Each section is open in the union, scheme-theoretically. -/
@[expose] public noncomputable section
set_option maxHeartbeats 199000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set Scheme.IdealSheafData Scheme.Hom

variable {X Y : Scheme.{0}} {i j : X ⟶ Y} [IsClosedImmersion i] [IsClosedImmersion j]

theorem single_section {p : Y ⟶ X} [Smooth p] (dim : ∀ y, p.rdim y = 1)
    (sec : i ≫ p = 𝟙 X) : p.SNC (fun _ : Unit => i.ker) := by
  have : Smooth (i ≫ p) := by rw [sec];infer_instance
  have fg := (smoothIdeal_ker_iff (i := i) (f := p) |>.mpr
    ⟨this,fun z => p.smoothAt _⟩).fg
  refine snc_iff.mpr fun y => ?_
  by_cases hy : y ∈ i.ker.support
  · obtain ⟨z,rfl⟩ := (i.mem_support_ker _).mp hy
    have h := ((i ≫ p).smoothAt z).exists_coord_closed (p.smoothAt _)
    have zero : (i ≫ p).rdim z = 0 := by rw [sec,rdim_of_etale]
    rw [dim,zero,Nat.sub_zero] at h
    obtain ⟨t,ht,he⟩ := h
    rw [Set.range_unique] at he
    exact SNCAt.of_coord (D := fun _ : Unit => i.ker) (fun _ => fg.fgAt _) ht
      (e := fun _ => default) (Function.injective_of_subsingleton _) (fun _ => he)
  · exact SNCAt.of_inactive (fun _ => hy) (p.smoothAt _)

omit [IsClosedImmersion i] [IsClosedImmersion j] in
theorem ker_union_le : i.ker * j.ker ≤ i.ker := by
  rw [le_iff_stalk]
  intro x
  rw [stalk_mul];exact Ideal.mul_le_left

theorem union_open (h : Disjoint (range i) (range j)) :
    ∃ c : X ⟶ (i.ker * j.ker).subscheme,
      IsOpenImmersion c ∧ c ≫ (i.ker * j.ker).subschemeι = i := by
  let I := i.ker * j.ker
  let U : Y.Opens := j.ker.support.compl
  have hi : range i ⊆ range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx hj => Set.disjoint_left.mp h hx ((j.mem_support_ker _).mp hj)
  let u := IsOpenImmersion.lift U.ι i hi
  have hu : u ≫ U.ι = i := IsOpenImmersion.lift_fac ..
  let c := IsClosedImmersion.lift I.subschemeι i (by
    rw [ker_subschemeι];exact ker_union_le)
  have hc : c ≫ I.subschemeι = i := IsClosedImmersion.lift_fac ..
  have sq : IsPullback u (𝟙 X) U.ι i :=
    .of_vert_isIso_mono ⟨by rw [hu,Category.id_comp]⟩
  have : IsClosedImmersion u := MorphismProperty.of_isPullback sq.flip inferInstance
  have hj : j.ker.comap U.ι = ⊤ := by
    rw [← support_eq_bot_iff,support_comap]
    exact le_bot_iff.mp fun x hx => (x.property hx).elim
  have pb := isPullback_of_isClosedImmersion u I.subschemeι c U.ι (hu.trans hc.symm)
    (by rw [ker_subschemeι,show I = i.ker * j.ker from rfl,comap_mul,hj,← show (1 : U.toScheme.IdealSheafData) = ⊤ from rfl,
        mul_one];exact comap_ker_of_isOpenImmersion _ sq)
  exact ⟨c,MorphismProperty.of_isPullback pb inferInstance,hc⟩

theorem union_snc {p : Y ⟶ X} {ι : Type} {D : ι → Y.IdealSheafData}
    (h : Disjoint (range i) (range j)) (hd : p.SNC D)
    (hi : p.SNC (fun _ : Unit => i.ker)) (hj : p.SNC (fun _ : Unit => j.ker))
    (di : ∀ y ∈ range i, ∀ k, y ∉ (D k).support)
    (dj : ∀ y ∈ range j, ∀ k, y ∉ (D k).support) :
    p.SNC (Sum.elim D (fun _ : Unit => i.ker * j.ker)) := by
  have := hd.finite
  have both : p.SNC (fun _ : Unit => i.ker * j.ker) := by
    have fg := (hi.fg ()).mul (hj.fg ())
    refine snc_iff.mpr fun y => ?_
    by_cases yi : y ∈ i.ker.support
    · have yj : y ∉ j.ker.support := by
        rw [i.mem_support_ker] at yi
        rw [j.mem_support_ker]
        exact Set.disjoint_left.mp h yi
      apply (hi.sncAt y).of_stalk_eq (E := fun _ : Unit => i.ker * j.ker) (fun _ => fg.fgAt y)
        (e := fun _ => ()) (Function.injective_of_subsingleton _)
      intro k
      rw [stalk_mul,not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp yj),Ideal.mul_top]
    · apply (hj.sncAt y).of_stalk_eq (E := fun _ : Unit => i.ker * j.ker) (fun _ => fg.fgAt y)
        (e := fun _ => ()) (Function.injective_of_subsingleton _)
      intro k
      rw [stalk_mul,not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp yi),Ideal.top_mul]
  refine snc_iff.mpr fun y => ?_
  by_cases hy : y ∈ (i.ker * j.ker).support
  · have out : ∀ k, y ∉ (D k).support := by
      rw [support_mul] at hy
      exact Or.elim hy (fun hi => di _ ((i.mem_support_ker _).mp hi))
        (fun hj => dj _ ((j.mem_support_ker _).mp hj))
    refine (both.sncAt _).of_eventually_eq (e := fun _ => ()) ?_ ?_
    · rintro ⟨k|k,hk⟩ ⟨l|l,hl⟩ _ <;> first
      | exact (out _ hk).elim
      | exact (out _ hl).elim
      | exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim ..))
    · rintro ⟨k|k,hk⟩
      · exact (out _ hk).elim
      · exact .of_forall fun _ => rfl
  · let e : active y (Sum.elim D (fun _ : Unit => i.ker * j.ker)) → ι
      | ⟨.inl k,_⟩ => k
      | ⟨.inr _,hk⟩ => (hy hk).elim
    have he (k) : Sum.inl (e k) = k.val := by
      obtain ⟨k|k,hk⟩ := k
      · rfl
      · exact (hy hk).elim
    exact (hd.sncAt _).of_eventually_eq (e := e)
      (fun k l eq => Subtype.ext (by rw [← he k,← he l,eq]))
      (fun k => by rw [← he k];exact .of_forall fun _ => rfl)

end AbsoluteHodge.Bridge.Disk.Layers
