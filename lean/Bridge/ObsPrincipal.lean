module
public import Bridge.ObsNormalize

/-! The marked rational observation of a smooth projective family of
fixed relative dimension on a principal open over the rationals. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.Spec MumfordTate.Spec.Patch Curves
open AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix

theorem principal_frames_dim (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f))
    (h : Z.Proj) {d : ℕ} (hd : Z.Dim d) (a : domainQ f) (p : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (e : (Z.B (principalMap f a) ℂ).slice (2*(p:ℤ)) ≃ₗ[ℂ] (I → ℂ))
      (X : Obs a I),
      X.F = flags h (principalMap f) (2*(p:ℤ)) (a := a) e p ∧
      (∀ v : I → ℂ, (∀ i, ∃ m : ℤ, (m:ℂ) = v i) →
        ∃ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)), e (scalarBetti (T := Z) w) = v) ∧
      ∀ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)),
        ∀ j, ∃ q : ℚ, ↑q = e (scalarBetti (T := Z) w) j := by
  classical
  let s := principalMap f
  let m := 2*(p:ℤ)
  obtain ⟨I,fi,b,hb,hb'⟩ := int_basis m (Z.finiteType_pt (s a))
  let e := coords Z (s a) m b
  obtain ⟨J,hJ,i,hi⟩ := h.exists_closed
  let := Fintype.ofFinite J
  have : Mono i.hom := (Sch.mono_scheme_iff _).mp inferInstance
  have : CompactSpace (Z.space.pt (s a)) := Z.space.compactSpace_pt_of_universallyClosed _
  let L := frameWeyl Z h hd (s a) (i.hom.fs _) p e
  obtain ⟨B,hB,hL⟩ := real_matrix L
    (frameWeyl_real Z h hd (s a) (i.hom.fs _) p e (coords_conj Z (s a) m b))
  obtain ⟨c,hc,rat⟩ := rational_scale h hd i (s a) p b hB hL
  obtain ⟨D,hD,hp,hiso⟩ := positive_family h hd i s p e (coords_conj Z (s a) m b) hB hL hc
  have hrat : D.IsRat := by unfold Pairing.IsRat; rwa [hD]
  let X : Obs a I :=
    { B := D
      rat := hrat
      F := flags h s m e p
      pure := hp
      horiz := horizontal_flags f h m p e hp
      mon := mon h s m e
      compose := mon_comp h s m e
      integral := mon_int h s a m b hb hb'
      isometry := hiso
      equiv := mon_equiv h s m e p }
  exact ⟨I,fi,inferInstance,e,X,rfl,coords_int Z (s a) m b,
    fun w j => ⟨_,(coords_rat Z (s a) m b w j).symm⟩⟩

end AbsoluteHodge.Bridge.ObsGeom
