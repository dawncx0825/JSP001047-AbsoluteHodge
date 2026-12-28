module
public import Bridge.GatePrescribed
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [Field K]
variable {G X : SchFT K} {μ : Type} {D : μ → G.X.IdealSheafData}
    {d : ℕ} {U : G.X.IdealSheafData} {T : Fin d → G.X.IdealSheafData}
    {W : Option (Fin d) → G.X.IdealSheafData}

theorem layer_zero {g : G.X.Raw}
    (h : ContainsAll (G := G) (Option.elim · U T) W g) (p : X.X ⟶ G.X)
    (hp : U ≤ p.ker) {Z : SchFT K} (z : Z ⟶ X)
    (hz : ∀ i, (T i).comap p ≤ z.hom.ker ∨ (W (some i)).comap p ≤ z.hom.ker) :
    (z.hom ≫ p).rawMap g = 0 := by
  apply h
  rintro (_|i)
  · exact Or.inl (hp.trans (Scheme.Hom.le_ker_comp _ _))
  · rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,le_map_iff_comap_le]
    exact hz i

def Marked (s : K →+* ℂ) (p q : X.X ⟶ G.X) (d : ℕ)
    (D : μ → G.X.IdealSheafData) (L : G.X.Line) : Prop :=
  ∃ (g : G.X.Raw) (I : G.X.IdealSheafData) (C : GateCrossing s X d),
    L.Reg g ∧ (∀ x, I.stalk x = Ideal.span {g x}) ∧ G.π.SNC (Option.elim · I D) ∧
    (C.z.hom ≫ p).rawMap g = 0 ∧ (C.z.hom ≫ q).rawMap g = 0 ∧
    (C.w.hom ≫ p).rawMap g = 0

theorem select_power [Infinite K] [IsProper G.π] [IsProper X.π]
    (s : K →+* ℂ) [PathConnectedSpace (X.pt (Sp.pt s))]
    (hd : 0 < d) (dim : ∀ x, X.π.rdim x = 2*d)
    (large : ∀ x, G.π.rdim x = 2*d+1)
    (sn : G.π.SNC (Sum.elim D (Option.elim · U T)))
    (p q : X.X ⟶ G.X) (c : X.X ⟶ U.subscheme) [IsOpenImmersion c]
    (e : c ≫ U.subschemeι = p) (hov : p ≫ G.π = X.π)
    [IsAffineHom p] (e' : U ≤ q.ker)
    (agree : ∀ i, (T i).comap p = (T i).comap q)
    (aff : ∀ i, IsAffineOpen ((T i).comap p).support.compl)
    {L : G.X.Line} (ha : L.IsVeryAmple G.π) :
    ∀ᶠ n : ℕ in atTop, Marked (G := G) (X := X) s p q d D (L^n) := by
  filter_upwards [prescribed sn (fun x => by
    rw [large,Fintype.card_option,Fintype.card_fin];omega) ha]
    with n h
  obtain ⟨g,I,W,reg,hi,ok,h,ha,van⟩ := h
  have hp : U ≤ p.ker := by
    rw [← e];exact U.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _)
  have hx := level_snc (X := X) h c e hov
  obtain ⟨C,hz,hw⟩ := crossing s WeakLefschetz.Boundary.assembled hd dim hx aff (fun i => by
    rw [support_comap];exact (ha _).preimage _)
  refine ⟨g,I,C,reg,hi,ok,layer_zero van p hp C.z ?_,layer_zero van q e' C.z ?_,
    layer_zero van p hp C.w ?_⟩
  · intro i;left;rw [hz];exact le_iSup (fun j => (T j).comap p) i
  · intro i;left;rw [hz,← agree];exact le_iSup (fun j => (T j).comap p) i
  · intro i;right;rw [hw];exact le_iSup (fun j => (W (some j)).comap p) i

#print axioms select_power
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
