module
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart

/-! Pull back the marking cover, and control the Betti change of basis
locally on the space of pairs over the same point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

section Cover
variable {E X T : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace T]
    {f : E → X} {g : T → X}

abbrev OverMark (f : E → X) (g : T → X) := {p : T × E // f p.2 = g p.1}

def overProj (p : OverMark f g) : T := p.val.1

theorem overProj_cover (hf : IsCoveringMap f) (hg : Continuous g) :
    IsCoveringMap (overProj (f := f) (g := g)) := by
  intro t
  let I := f ⁻¹' {g t}
  obtain ⟨hd,U,ht,ho,_,a,ha⟩ := hf (g t)
  let V := g ⁻¹' U
  let p : OverMark f g → T := overProj
  let l : V → U := fun x => ⟨g x,x.property⟩
  let r : (p ⁻¹' V) → (f ⁻¹' U) := fun x => ⟨x.val.val.2,by
    change f x.val.val.2 ∈ U
    rw [x.val.property]
    exact x.property⟩
  have back (x : U × I) : f (a.symm x) = x.1 := by
    simpa using (ha (a.symm x)).symm
  let A : (p ⁻¹' V) ≃ₜ (V × I) :=
    { toFun := fun x => (⟨p x.val,x.property⟩,(a (r x)).2)
      invFun := fun x => ⟨⟨(x.1,(a.symm (l x.1,x.2)).val),back (l x.1,x.2)⟩,x.1.property⟩
      left_inv := by
        intro x
        have he : l ⟨p x.val,x.property⟩ = (a (r x)).1 :=
          Subtype.ext (x.val.property.symm.trans (ha (r x)).symm)
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change (a.symm (l ⟨p x.val,x.property⟩,(a (r x)).2)).val = _
        rw [he,Prod.mk.eta,Homeomorph.symm_apply_apply]
      right_inv := by
        intro x
        refine Prod.ext rfl ?_
        change (a (a.symm (l x.1,x.2))).2 = _
        rw [Homeomorph.apply_symm_apply]
      continuous_toFun := by unfold p overProj r;fun_prop
      continuous_invFun := by unfold l;fun_prop }
  have hh : IsEvenlyCovered p t I :=
    ⟨hd,V,ht,ho.preimage hg,(ho.preimage hg).preimage (by unfold p overProj;fun_prop),A,fun _ => rfl⟩
  exact hh.to_isEvenlyCovered_preimage
end Cover

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (V : ArithmeticSystem p W I)

theorem shift_deck (l : C(W.Mark,W.Mark)) (h : W.loc.comp l = W.loc) (x y : W.Mark) :
    V.shift x (l x) (DFunLike.congr_fun h.symm x) =
    V.shift y (l y) (DFunLike.congr_fun h.symm y) := by
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  have e : q.map W.loc ≍ (q.map l).map W.loc := by
    rw [← Path.Homotopic.Quotient.map_comp]
    exact (show ∀ f g : C(W.Mark,W.Pt), f = g → q.map f ≍ q.map g from
      by rintro _ _ rfl; rfl) _ _ h.symm
  have h' := V.betti_shift x y (l x) (l y) (by exact DFunLike.congr_fun h.symm x)
    (by exact DFunLike.congr_fun h.symm y) _ _ e
  simpa only [V.betti_loc,one_mul,mul_one] using h'.symm

theorem shift_local (x y : W.Mark) (e : W.loc x = W.loc y) :
    ∀ᶠ a : W.Mark × W.Mark in 𝓝 (x,y),
      ∀ d, V.shift a.1 a.2 d = V.shift x y e := by
  obtain ⟨l,⟨hl,he⟩,-⟩ := W.covering.existsUnique_continuousMap_lifts W.loc x y e.symm
  have h : W.loc.comp l = W.loc := ContinuousMap.ext (congrFun he)
  obtain ⟨U,hU,hy,hi⟩ := W.covering.isLocalHomeomorph.isLocallyInjective y
  have hU' := hU.mem_nhds hy
  filter_upwards [continuous_snd.continuousAt hU',
    (l.continuous.comp continuous_fst).continuousAt (show U ∈ 𝓝 (l x) from hl.symm ▸ hU')] with a ha hb
  intro d
  have eq : a.2 = l a.1 := hi ha hb (d.symm.trans (DFunLike.congr_fun h.symm a.1))
  have hh := shift_deck V l h a.1 x
  have E (u s t : W.Mark) (r : W.loc u = W.loc s) (r' : W.loc u = W.loc t) (e : s = t) :
      V.shift u s r = V.shift u t r' := by subst t; rfl
  exact (E _ _ _ _ _ eq).trans (hh.trans (E _ _ _ _ _ hl))

end AbsoluteHodge.Bridge.Disk
