module

public import OAI.NumberTheory.BirchSwinnertonDyer.Covers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RET
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full

/-! The finite orbit of one specified vector produces a finite étale cover
with a marked point. No finiteness of the full monodromy image is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common Plate
open scoped Common.Analytic

section
variable {X : Type} [TopologicalSpace X] {F : X → Type}
    (T : PathSys F) {x : X} (v : F x)

def orbitSystem : PathSys (fun y => ↥(Set.range fun p : PathQ x y => T.along p v)) where
  along {_ _} p u := ⟨T.along p u.val, by
    obtain ⟨q,hq⟩ := u.property
    exact ⟨q.trans p,by dsimp only at hq ⊢; rw [T.along_trans,hq]⟩⟩
  along_refl u := Subtype.ext (T.along_refl _)
  along_trans p q u := Subtype.ext (T.along_trans p q _)

theorem finite_orbit_system [OpenLC X]
    (h : (Set.range fun p : PathQ x x => T.along p v).Finite) :
    IsFiniteCover (orbitSystem T v).proj := by
  apply PathSys.isFiniteCover_proj
  intro y
  change (Set.range fun p : PathQ x y => T.along p v).Finite
  by_cases hy : Nonempty (PathQ x y)
  · obtain ⟨q⟩ := hy
    apply (h.image (T.along q)).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨p.trans q.symm,rfl⟩,by dsimp only; rw [T.along_trans,T.along_along_symm]⟩
  · exact Set.finite_empty.subset (by rintro _ ⟨p,_⟩; exact (hy ⟨p⟩).elim)

/-- Every point on the orbit cover is reached from the distinguished sheet. -/
theorem path_connected_orbit [OpenLC X] :
    PathConnectedSpace (orbitSystem T v).Total := by
  let o := orbitSystem T v
  let v₀ : ↥(Set.range fun p : PathQ x x => T.along p v) :=
    ⟨v,⟨.refl x,T.along_refl v⟩⟩
  let u := o.fiber x v₀
  have joined (a : o.Total) : Joined u.val a := by
    obtain ⟨y,w⟩ := a
    obtain ⟨p,hp⟩ := w.property
    have h : o.along p v₀ = w := Subtype.ext hp
    exact (o.isCoveringMap_proj.joined_iff u (o.fiber y w)).mpr
      ⟨p,(o.maps_fiber p v₀).symm.trans (congrArg (o.fiber y) h)⟩
  exact ⟨⟨u.val⟩,fun a b => (joined a).symm.trans (joined b)⟩

theorem flat_orbit_system [OpenLC X] :
    (T.comap (orbitSystem T v).continuous_proj).Flat
      (fun a => a.val.val) := by
  let o := orbitSystem T v
  intro a b p
  have h : o.along (p.push o.continuous_proj) a.val = b.val := by
    apply (o.fiber b.base).injective
    exact (o.maps_fiber (p.push o.continuous_proj) a.val).trans (o.isCoveringMap_proj.taut_flat p)
  exact congrArg Subtype.val h

theorem orbit_system_point [OpenLC X] {Y : Type} [TopologicalSpace Y]
    (e : Y ≃ₜ (orbitSystem T v).Total) {u : Y → X} (hu : Continuous u)
    (he : (orbitSystem T v).proj ∘ e = u) :
    ∃ y : Y, u y = x ∧ ∃ w : ∀ b, F (u b), (T.comap hu).Flat w ∧ HEq (w y) v := by
  subst u
  let o := orbitSystem T v
  let s : o.Total := ⟨x,⟨v,⟨.refl x,T.along_refl v⟩⟩⟩
  refine ⟨e.symm s,congrArg o.proj (e.apply_symm_apply s),fun b => (e b).val.val,?_,?_⟩
  · rw [PathSys.comap_comp T o.continuous_proj e.continuous]
    exact (flat_orbit_system T v).comap e.continuous
  · exact (show ∀ b : o.Total, b = s → HEq b.val.val v by
      rintro _ rfl; rfl) _ (e.apply_symm_apply s)
end

variable {k K : Type} [Field k] [Field K]

theorem orbit_cover [IsAlgClosed k] (X : Sch k) [Smooth X.scheme.hom]
    [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
    (σ : k →+* ℂ) [OpenLC (X.pt σ)]
    {F : X.pt σ → Type} (T : PathSys F) (x : X.pt σ) (v : F x)
    (h : (Set.range fun p : PathQ x x => T.along p v).Finite) :
    ∃ (Y : Sch k) (u : Y ⟶ X), u.IsEtCover ∧ ConnectedSpace (Y.pt σ) ∧ ∃ y : Y.pt σ, u.app σ y = x ∧
      ∃ w : ∀ b, F (u.app σ b), (T.comap (u.continuous_app σ)).Flat w ∧ HEq (w y) v := by
  obtain ⟨Y,u,hu,e,he⟩ := X.exists_etCover σ _ (finite_orbit_system T v h)
  have := path_connected_orbit T v
  exact ⟨Y,u,hu,e.connectedSpace_iff.mpr inferInstance,orbit_system_point T v e (u.continuous_app σ) he⟩

theorem etale_point_lift [IsAlgClosed K] {X Y : Sch k} {u : Y ⟶ X} (hu : u.IsEtCover)
    (r : k →+* K) (t : K →+* ℂ) (x : X.pt r) (y : Y.pt (t.comp r))
    (h : u.app _ y = X.map t rfl x) :
    ∃ z : Y.pt r, u.app r z = x ∧ Y.map t rfl z = y := by
  let a := RingHom.id K
  let v := (X.bc r).ofPt (a := a) x
  have h' (i : (Sch.spec a).pt t) : (u.bc r).app t y = v.app t i := by
    have hi : i = ⟨t, rfl⟩ := Subtype.ext i.property
    rw [hi]
    exact h
  have : IsIso (Sch.spec a).scheme.hom :=
    (Sch.prop_model_iff (MorphismProperty.isomorphisms Scheme) (Sch.specModel a) _).mp
      (show IsIso (spMap a) by unfold a; rw [spMap_id]; infer_instance)
  obtain ⟨w,hw,hw'⟩ := (hu.bc r).full t v (fun _ => y) continuous_const h'
  refine ⟨w.app a (Sch.specId a), ?_, ?_⟩
  · exact (congrArg (fun z => Sch.NatHom.app z a (Sch.specId a)) hw).trans
      ((X.bc r).ofPt_app_id _)
  · have eq := w.naturality t (show t.comp a = t from rfl) (Sch.specId a)
    rw [hw'] at eq
    exact eq.symm

end AbsoluteHodge.Bridge
