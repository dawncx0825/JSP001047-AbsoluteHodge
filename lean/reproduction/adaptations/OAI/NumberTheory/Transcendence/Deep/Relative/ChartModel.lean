module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.SchemeU
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Bundle
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkGaussET
public import OAI.NumberTheory.Transcendence.Geo.Ncf.GM
import OAI.NumberTheory.Transcendence.Geo.Log.Bounded
import OAI.NumberTheory.Transcendence.Deep.Frob.Ncf
import OAI.NumberTheory.Transcendence.Deep.Frob.LocOmega
import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC

/-!
# U of a chart model

For a chart of a measuring line, we use a projective model G at
parameter s=pX. Its U cohomology maps to the log de Rham bundle on the
chart. We always take length m large enough for a direct untruncated
comparison map.

Both charts get such models, and this comparison becomes an isomorphism
after localization along the ordinary locus (polynomial aspects of those
claims elsewhere).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Filter

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open LogFam SchemeU MumfordTate.M

attribute [local instance] action
attribute [local irreducible] TraySh.U TraySh.U.map TraySh.U.base

section

private lemma sub_bc {R A M N : Type*} [CommRing R] [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module A N]
    {σ : R →+* A} {f : M →ₛₗ[σ] N}
    (h : IsBC σ f) (hs : Subsingleton M) : Subsingleton N := by
  have z (y : N) : y = 0 := by
    induction y using h.induction with
    | smul a m => rw [hs.elim m 0]; simp
    | add _ _ hy hy' => rw [hy, hy', zero_add]
  exact ⟨fun a b => (z a).trans (z b).symm⟩

lemma readyBounds_bc {J : Type} [SmallCategory J] {S T : LogSch} {u : S ⟶ T}
    {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {m : ℕ} {f : DMap X Y u}
    (b : ReadyBounds Y m) (hf : f.IsBC) : ReadyBounds X m :=
  fun j x i hi =>
    have := sub_bc (((hf.app j).omegaBC x).piece i) (b j _ i hi)
    this

end

abbrev Bound (S : Stage) (c : S.Chart) := Ready (S.C.chartLog c)

lemma eventually_bound [NcfFacts] (S : Stage) (c : S.Chart) :
    ∀ᶠ m in atTop, Bound S c m := by
  have solid : Solid (S.C.chartLog c) := (S.C.ncf_chart c).solid c.sep
  have hb : ∀ᶠ m : ℕ in atTop, ReadyBounds (S.C.chartLog c) m := by
    unfold ReadyBounds
    rw [eventually_all]
    intro i
    let Z := (S.C.chartLog c).obj i
    have hπ : IsSFT Z.π.hom := solid.sft i
    have : CompactSpace c.baseLog.X := inferInstanceAs (CompactSpace (Sp ℚ[X]))
    have hc : CompactSpace Z.X := QuasiCompact.compactSpace_of_compactSpace Z.π.hom
    obtain ⟨n, hn⟩ := (Z.diff.bounded (solid.flat i).2.ft).2
    filter_upwards [eventually_ge_atTop (n.toNat+1)] with m hm
    exact fun x j hj => hn x j (by omega)
  exact hb.mono fun m h => ⟨fun i => ((S.C.ncf_chart c).hasCoord i).cancel, h⟩

abbrev prime (p : ℕ) [Fact p.Prime] : Nat.Primes := ⟨p, Fact.out⟩
abbrev scale (p : ℕ) [Fact p.Prime] := Beacon.scale (prime p)

structure ChartModel (S : Stage) (p : ℕ) [Fact p.Prime] (c : S.Chart) where
  G : S.J ⥤ SchFT ℤ[X]
  projective (i : S.J) : IsProjective (G.obj i).π
  cart : SFT.CartNat (Sp.map (scale p)) (S.C.chart c) G

abbrev ofBeacon (S : Stage) (p : ℕ) [Fact p.Prime] (M : Beacon.Model S.beacon (prime p)) :
    ChartModel S p S.C.aff := ⟨M.G, M.projective, M.cart⟩

namespace ChartModel
variable {S : Stage} {c : S.Chart} {p : ℕ} [Fact p.Prime]
variable (D : ChartModel S p c)

abbrev tray := u D.G
abbrev H (m : ℕ) := (D.tray m).hcell S.markCell S.r

lemma finite [SchemeU.Facts] (m : ℕ) : Module.Finite ℤ[X] (D.H m) :=
  Facts.finite D.G D.projective m _ _

abbrev center : (centerSites D.G).Map (sites (fam D.G)) := centerIn D.G

lemma centered (m : ℕ) :
    MumfordTate.M.Centered D.center (D.tray m).cdga.cx (Polynomial.X : ℤ[X]) S.markCell :=
  (scal D.G m).centered_of_closed (closed_centerIn _)
    (fun i => (bounded D.G m i).1)
    (fun i x hx => unit D.G m i x _
      (((D.G.obj i).π.isUnit_spStalk _ _).mpr (centerIn_covers D.G i x hx)))
    S.markCell

lemma over : Over D.G (S.C.chartLog c) (𝟙 (Sp ℚ[X])) (scale p) D.cart.toNat := by
  intro i; erw [Category.id_comp]; exact (D.cart.app i).over

variable {m : ℕ} (b : Bound S c m)

abbrev pullBundle := D.over.pullD b

lemma pullBundle_scal :
    (scal D.G m).Maps (constMap (S.C.chartLog c) (LogSch.spScalars ℚ[X]))
      (scale p) (D.pullBundle b).arrow :=
  D.over.pullD_scal b

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

/-! Transport along the logarithmic de Rham identification. -/

section
variable {A B : Type} [CommRing A] [CommRing B]
    {J : Type} [SmallCategory J] {S : LogSch}
    {M : Type} [AddCommGroup M] [Module A M] {σ : A →+* B}
    {F G F' G' : Jᵒᵖ ⥤ Cx.{0}}

/-- Explicit presentation of the definitional identity between sheaf
sections and the evaluation of their hypercohomology theory. -/
abbrev asHyper (U : DiffSpace.SheafTheory) (Y : J ⥤ DiffSpace)
    (P : (Jᵒᵖ ⥤ Cx.{0}) → Type) (x : P (U.coeffs Y).Rsections) :
    P (U.hyper.eval Y) := x

private theorem asHyper_heq (U : DiffSpace.SheafTheory) (Y : J ⥤ DiffSpace)
    (P : (Jᵒᵖ ⥤ Cx.{0}) → Type) (x : P (U.coeffs Y).Rsections) :
    HEq (asHyper U Y P x) x := HEq.rfl

abbrev asDR (X : J ⥤ LogFam S) (W : Cell J) (i : ℤ) (x : (forms X).hcell W i) :
    hcell X W i :=
  asHyper DiffSpace.deRham (spaces X) (fun G => (W.coh G).H i) x

private theorem asDR_heq (X : J ⥤ LogFam S) (W : Cell J) (i : ℤ)
    (x : (forms X).hcell W i) : HEq (asDR X W i x) x :=
  asHyper_heq DiffSpace.deRham (spaces X) (fun G => (W.coh G).H i) x

theorem scalar_dr (X : J ⥤ LogFam S) (b : B →+* S.X.𝒪.Sections) :
    letI : (coeffs X).Scalar B := (constMap X b).scalar
    HEq (drScalar X b) (inferInstance : Cx.ScalarF B (coeffs X).Rsections) := by
  let : (coeffs X).Scalar B := (constMap X b).scalar
  exact of_Rsections X b
    (fun _ s => HEq s (inferInstance : Cx.ScalarF B (coeffs X).Rsections)) HEq.rfl

variable (W : Cell J) (i : ℤ)

/-- Move the map and its base change property together, before specializing
the diagrams. Record its values by heterogeneous equality. -/
theorem exists_adapt [s : Cx.ScalarF B F] [s' : Cx.ScalarF B F']
    (e : F = F') (a : HEq s s') (f : M →ₛₗ[σ] (W.coh F').H i) :
    ∃ a : M →ₛₗ[σ] (W.coh F).H i, (∀ x, HEq (a x) (f x)) ∧ (IsBC σ f → IsBC σ a) := by
  cases e
  cases eq_of_heq a
  exact ⟨f,fun _ => HEq.rfl,id⟩

private theorem adapt_nat (ef : F = F') (eg : G = G')
    {u : Cx.NatX F G} {v : Cx.NatX F' G'}
    (h : ∀ j, HEq (u.app j) (v.app j))
    {x : (W.coh F).H i} {y : (W.coh G).H i}
    {x' : (W.coh F').H i} {y' : (W.coh G').H i}
    (hx : HEq x x') (hy : HEq y y') (hv : (W.cohNat v).H i x' = y') :
    (W.cohNat u).H i x = y := by
  cases ef
  cases eg
  cases eq_of_heq hx
  cases eq_of_heq hy
  have huv : u = v := Cx.NatX.ext fun j => eq_of_heq (h j)
  cases huv
  exact hv

end

section

variable {A B : Type} [CommRing A] [CommRing B] {J : Type} [SmallCategory J]
    {S : LogSch} {M : J ⥤ SchFT A} {X : J ⥤ LogFam S} {s : S.X ⟶ Sp B}
    {σ : A →+* B} {j : spaceOf X ⟶ plain M} {m : ℕ}
    (h : Over M X s σ j) (r : Ready X m)

def rawPull (W : Cell J) (i : ℤ) :
    letI := (constMap X s.spSections).scalar
    (u M m).hcell W i →ₛₗ[σ] (forms X).hcell W i :=
  letI := (constMap X s.spSections).scalar
  ⟨((h.pullD r).hcell W i).toAddHom, h.pullD_act r W i⟩

def wrapped (W : Cell J) (i : ℤ) :
    letI := drScalar X s.spSections
    (u M m).hcell W i →ₛₗ[σ] hcell X W i :=
  letI := drScalar X s.spSections
  letI := (constMap X s.spSections).scalar
  (exists_adapt W i (DR_eq X) (scalar_dr X s.spSections) (rawPull h r W i)).choose

theorem wrapped_heq (W : Cell J) (i : ℤ) (x : (u M m).hcell W i) :
    HEq (wrapped h r W i x) ((h.pullD r).hcell W i x) :=
  letI := drScalar X s.spSections
  letI := (constMap X s.spSections).scalar
  (exists_adapt W i (DR_eq X) (scalar_dr X s.spSections) (rawPull h r W i)).choose_spec.1 x

lemma wrapped_nat
    {C : Type} [CommRing C] {T : LogSch} {Y : J ⥤ LogFam T} {t : T.X ⟶ Sp C}
    {τ : A →+* C} {k : spaceOf Y ⟶ plain M}
    (h' : Over M Y t τ k) (r' : Ready Y m)
    {v : T ⟶ S} (g : DMap Y X v)
    (φ : B →+* C) (e : v.hom ≫ s = t ≫ Sp.map φ) (ec : φ.comp σ = τ)
    (ej : ∀ i, (g.app i).hom.hom ≫ j.app i = k.app i)
    (W : Cell J) (i : ℤ) (x : (u M m).hcell W i) :
    g.hcell W i (wrapped h r W i x) = wrapped h' r' W i x :=
  adapt_nat W i (DR_eq X) (DR_eq Y) (u := g.dr) (v := g.coeffArrow.rg)
    (fun _ => HEq.rfl) (wrapped_heq h r W i x) (wrapped_heq h' r' W i x)
    (h.pullD_natural r h' r' g φ e ec ej W i x)

lemma wrapped_apply (W : Cell J) (i : ℤ) (x : (u M m).hcell W i) :
    wrapped h r W i x = asDR X W i ((h.pullD r).hcell W i x) :=
  eq_of_heq ((wrapped_heq h r W i x).trans (asDR_heq X W i _).symm)

lemma wrapped_localized [Facts] [Tray.Poincare.{0}] [IsNoetherianRing A]
    {N : J ⥤ SchFT B} (a : SFT.CartNat (Sp.map σ) N M)
    (S : Submonoid A) (hl : letI := σ.toAlgebra; IsLocalization S B)
    (r : Ready (fam N) m) (hs : ∀ i, Smooth (N.obj i).π) (W : Cell J) (i : ℤ) :
    letI := drScalar (fam N) (ident B).spSections
    IsBC σ (wrapped (overCart a) r W i) :=
  letI := drScalar (fam N) (ident B).spSections
  letI := (constMap (fam N) (ident B).spSections).scalar
  (exists_adapt W i (DR_eq (fam N)) (scalar_dr (fam N) (ident B).spSections)
    (rawPull (overCart a) r W i)).choose_spec.2 (localized a S hl r hs W i)

end

def toBundle : D.H m →ₛₗ[scale p] S.Bundle c :=
  wrapped D.over b S.markCell S.r

lemma toBundle_apply (x : D.H m) :
    D.toBundle b x = asDR (S.C.chartLog c) S.markCell S.r
      ((D.pullBundle b).hcell S.markCell S.r x) :=
  wrapped_apply D.over b S.markCell S.r x

variable {A : Type} [CommRing A]

section

variable {F : S.J ⥤ SchFT A} {v : ℚ[X] →+* A}
    (a : SFT.CartNat (Sp.map v) F (S.C.chart c)) (hv : IsUnit (v c.d))

include b a hv in
lemma ready_of_cart : Ready (fam F) m :=
  ⟨fun _ => LogSch.units_isCancel _, readyBounds_bc b.bounds
    ((S.C.ncf_chart c).logOrd_isBC a (S.C.notMem_baseIdeal c hv))⟩

abbrev meetCart : SFT.CartNat (Sp.map (v.comp (scale p))) F D.G :=
  (a.comp D.cart).cast (Sp.map_comp ..).symm

lemma mapN_meet (x : D.H m) :
    S.markCell.mapN F S.r (S.C.meet c a hv S.markCell S.r (D.toBundle b x)) =
      wrapped (overCart (D.meetCart a)) (ready_of_cart b a hv) S.markCell S.r x := by
  refine (S.C.mapN_meet c a hv (D.toBundle b x)).trans ?_
  exact wrapped_nat D.over b (overCart (D.meetCart a)) (ready_of_cart b a hv)
    (S.C.meetLog c a hv) v ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
    (fun _ => rfl) S.markCell S.r x

lemma isBC_meet [Facts] [Tray.Poincare.{0}]
    (U : Submonoid ℤ[X]) (hl : letI := (v.comp (scale p)).toAlgebra; IsLocalization U A)
    (hs : ∀ i, Smooth (F.obj i).π) :
    IsBC (v.comp (scale p))
      (fun x => S.C.meet c a hv S.markCell S.r (D.toBundle b x)) := by
  let e := S.markCell.mapN F S.r
  have h := wrapped_localized (D.meetCart a) U hl (ready_of_cart b a hv) hs S.markCell S.r
  have h' := (IsBC.of_linearEquiv e.symm).comp h
  simp only [← D.mapN_meet b a hv, e, LinearEquiv.symm_apply_apply] at h'
  exact h'

end

lemma isBC_total [Facts] [Tray.Poincare.{0}] (c' : S.Lift c)
    (U : Submonoid ℤ[X]) (hl : letI := (c'.map.comp (scale p)).toAlgebra; IsLocalization U S.R) :
    IsBC (c'.map.comp (scale p)) (fun x => S.rat c' (D.toBundle b x)) :=
  D.isBC_meet b (S.ordChartCart c') c'.d_unit U hl S.smooth_atOrdinary

variable [Algebra ℚ A] {x z : A}

abbrev pointCart (e : S.At c x z) := D.meetCart (S.ptChartCart e)

include b in
lemma ready_point (e : S.At c x z) (hx : S.On x) : Ready (fam (S.fibers x)) m :=
  ready_of_cart b (S.ptChartCart e) (e.isUnit hx)

lemma mapN_placeN (e : S.At c x z) (hx : S.On x) (w : D.H m) :
    S.markCell.mapN (S.fibers x) S.r (S.placeN hx e (D.toBundle b w)) =
      wrapped (overCart (D.pointCart e)) (ready_point b e hx) S.markCell S.r w :=
  D.mapN_meet b _ _ w

lemma pointCart_over (e : S.At c x z) (i) :
    ((D.pointCart e).app i).hom ≫ (D.G.obj i).π =
      ((S.fibers x).obj i).π ≫ Sp.map (integralAt (p * z)) := by
  exact ((D.pointCart e).app i).over.trans
    (congrArg (fun v => _ ≫ Sp.map v) (Stage.scale_at (prime p) z))

lemma pointCart_change {B : Type} [CommRing B] [Algebra ℚ B] {y u : B}
    (f : A →+* B) (h : f x = y)
    (e : S.At c x z) (e' : S.At c y u) (i) :
    ((S.changeCart f h).app i).hom ≫ ((D.pointCart e).app i).hom =
      ((D.pointCart e').app i).hom := by
  have k :
      ((S.changeCart f h).app i).hom ≫ ((S.ptChartCart e).app i).hom =
        ((S.ptChartCart e').app i).hom := by
    have := S.mono_chartCart (c := c) i
    rw [← cancel_mono ((S.C.chartCart c).app i).hom, Category.assoc]
    erw [SFT.CartNat.factor_hom, SFT.CartNat.factor_hom, SFT.CartNat.factor_hom]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (D.cart.app i).hom) k)

private lemma cast_toNat {J : Type} [SmallCategory J] {X Y : Scheme.{0}}
    {F : J ⥤ SFT X} {G : J ⥤ SFT Y} {u v w : X ⟶ Y}
    (a : SFT.CartNat u F G) (e : u = v) (e' : u = w) :
    (a.cast e).toNat = (a.cast e').toNat := rfl

lemma beacon_pointCart (M : Beacon.Model S.beacon (prime p)) (x : A) :
    ((ofBeacon S p M).pointCart (S.at_aff x)).toNat =
      (S.modelCart (p := prime p) M x).toNat := by
  apply cast_toNat

end ChartModel

end OAI.NumberTheory.Transcendence.Deep.Rel
