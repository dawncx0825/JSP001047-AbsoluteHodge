module

public import OAI.NumberTheory.Transcendence.Geo.Katz.Disk
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

/-!
# Ordinary fibers of the disk comparison

We map analytic relative forms on the disk to holomorphic
forms on a fiber. This proves the specialization assertion of
`Solution` in the disk theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Katz

open Analytic LogFam Geo

namespace Fiber

variable {J : Type*} [Category* J]
  {K : Type} [CommRing K]
  (κ : K →+* ℂ) (Y : J ⥤ SchFT K)
  (W : Cell J) (i : ℤ)

abbrev alg := Y ⋙ ofSFT _

abbrev an := Y ⋙ SFT.anFunctor (Sp.pt κ)

abbrev fc := (fiber κ Y).absDiff.cdga

abbrev c : (fc κ Y).ConstMap ℂ := (fiber κ Y).abs_over.constMap

abbrev ac := constMap (alg Y) (LogSch.spScalars K)

def arrow : (forms (alg Y)).Arrow (fc κ Y) := (cmp_allows κ Y).map.arrow

lemma scalar (j : J) (b : K) :
    ((cmp κ Y).toMap.app j).ring.sections
      (((alg Y).obj j).scalarSection (LogSch.spScalars K) b) =
      ((fiber κ Y).pl.obj j).A.holScalar (κ b) :=
  compareSpaces_scalar κ (Y.obj j) b

lemma maps : (ac Y).Maps (c κ Y) κ (arrow κ Y) :=
  (cmp_allows κ Y).maps _ _ _ (scalar κ Y)

def H : AddCommGrpCat := (fc κ Y).cx.hcell W i

instance : Module ℂ (H κ Y W i) :=
  letI := (c κ Y).scalar
  inferInstanceAs (Module ℂ ((fc κ Y).cx.hcell W i))

def compare : hcell (alg Y) W i →ₛₗ[κ] H κ Y W i :=
  letI := (c κ Y).scalar
  letI := (ac Y).scalar
  let φ : (forms (alg Y)).cx.hcell W i →ₛₗ[κ] H κ Y W i :=
    { (arrow κ Y).cx.hcell W i with map_smul' := (maps κ Y).semilinear.hcell_smul W i }
  φ.comp (hcoeff (alg Y) (LogSch.spScalars K) W i).toLinearMap

lemma compare_apply (u : hcell (alg Y) W i) :
    letI := (ac Y).scalar
    compare κ Y W i u =
      (arrow κ Y).cx.hcell W i (hcoeff (alg Y) (LogSch.spScalars K) W i u) := rfl

def betti : W.HSh (an κ Y) ℂ i →+ H κ Y W i :=
  (c κ Y).single.arrow.hcell W i

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

/- First compare the components of the coefficient maps, before applying
derived global sections. Transport across the two diagram identifications
only once, in the general lemma below. -/
private lemma natHEq {C : Type*} [Category* C] {F G F' G' : C ⥤ Cx.{0}}
    {u : Cx.NatX F G} {v : Cx.NatX F' G'} (ef : F = F') (eg : G = G')
    (h : ∀ j, HEq (u.app j) (v.app j)) : HEq u v := by
  subst F' G'
  exact heq_of_eq (Cx.NatX.ext fun j => eq_of_heq (h j))

private lemma eqSrc : Y.op ⋙ N K = (forms (alg Y)).cx.Rsections :=
  (DiffSpace.derived.eval_reindex (naiveSpaces K) Y).symm.trans (DR_eq (alg Y))

private lemma eqTgt : Y.op ⋙ Hol κ = (fc κ Y).cx.Rsections :=
  (DiffSpace.derived.eval_reindex (holSpaces κ) Y).symm.trans
    (DiffSpace.deRham.hyper_eval (Y ⋙ holSpaces κ))

private lemma hyper_point {A B : DiffSpace} (S : DiffSpace.SheafTheory) (f : A ⟶ B) :
    HEq (S.hyper.map f) (S.data.map f).rg := HEq.rfl

private lemma n_arrow (j : J) :
    DiffSpace.deRham.data.map ((compareSpaces κ).app (Y.obj j)) =
      (arrow κ Y).cx.app j := rfl

private lemma n_point (j : Jᵒᵖ) :
    HEq (((NtoHol κ).whisker Y.op).app j) ((arrow κ Y).cx.rg.app j) :=
  (hyper_point DiffSpace.deRham ((compareSpaces κ).app (Y.obj j.unop))).trans
    ((heq_of_eq (congrArg CxSh.Arrow.rg (n_arrow κ Y j.unop))).trans
      (heq_of_eq ((arrow κ Y).cx.rg_app j).symm))

private lemma n_eq : HEq ((NtoHol κ).whisker Y.op) (arrow κ Y).cx.rg :=
  natHEq (eqSrc Y) (eqTgt κ Y) (n_point κ Y)

private lemma augment_point {A : DiffSpace} (s : A.Scalar ℂ) :
    HEq s.augment s.constMap.single.rg := HEq.rfl

private lemma t_hom (j : J) :
    ((holScalars κ).app (Y.obj j)).constMap.single = (c κ Y).single.app j := rfl

private lemma t_point (j : Jᵒᵖ) :
    HEq (((toHol κ).whisker Y.op).app j) ((c κ Y).single.rg.app j) :=
  (augment_point ((holScalars κ).app (Y.obj j.unop))).trans
    ((heq_of_eq (congrArg CxSh.Hom.rg (t_hom κ Y j.unop))).trans
      (heq_of_eq ((c κ Y).single.rg_app j).symm))

private lemma t_eq : HEq ((toHol κ).whisker Y.op) (c κ Y).single.rg :=
  natHEq rfl (eqTgt κ Y) (t_point κ Y)

/- Simultaneous transport of both sides of a comparison on cell cohomology. -/
private lemma transfer (W : Cell J) (i : ℤ)
    {A B C A' B' C' : Jᵒᵖ ⥤ Cx.{0}}
    {f : Cx.NatX A C} {g : Cx.NatX B C}
    {f' : Cx.NatX A' C'} {g' : Cx.NatX B' C'}
    {x : (W.coh A).H i} {y : (W.coh B).H i}
    {x' : (W.coh A').H i} {y' : (W.coh B').H i}
    (eA : A = A') (eB : B = B') (eC : C = C')
    (ef : HEq f f') (eg : HEq g g') (ex : HEq x x') (ey : HEq y y')
    (h : (W.cohNat f').H i x' = (W.cohNat g').H i y') :
    (W.cohNat f).H i x = (W.cohNat g).H i y := by
  subst A' B' C'
  cases eq_of_heq ef
  cases eq_of_heq eg
  cases eq_of_heq ex
  cases eq_of_heq ey
  exact h

private lemma hcoeffHEq {S : LogSch} {R : Type} [CommRing R] (F : J ⥤ LogFam S)
    (α : R →+* S.X.𝒪.Sections) (x : hcell F W i) :
    letI := (constMap F α).scalar
    HEq x (hcoeff F α W i x) := HEq.rfl

set_option maxHeartbeats 800000 in
private lemma bridge (x : hcell (alg Y) W i) (z : W.HSh (an κ Y) ℂ i)
    (h : compare κ Y W i x = betti κ Y W i z) :
    (W.cohNat ((NtoHol κ).whisker Y.op)).H i x =
      (W.cohNat ((toHol κ).whisker Y.op)).H i z := by
  let := (ac Y).scalar
  have hh : (arrow κ Y).cx.hcell W i (hcoeff (alg Y) (LogSch.spScalars K) W i x) =
      (c κ Y).single.hcell W i z :=
    h.trans (DFunLike.congr_fun (Coeffs.Hom.hcell_arrow (c κ Y).single W i) z)
  refine transfer W i (f := (NtoHol κ).whisker Y.op) (g := (toHol κ).whisker Y.op)
    (f' := (arrow κ Y).cx.rg) (g' := (c κ Y).single.rg)
    (x := x) (y := z) (x' := hcoeff (alg Y) (LogSch.spScalars K) W i x) (y' := z)
    (eqSrc Y) rfl (eqTgt κ Y) (n_eq κ Y) (t_eq κ Y) ?_ ?_ ?_
  · exact hcoeffHEq W i (alg Y) (LogSch.spScalars K) x
  · exact HEq.rfl
  · exact hh

attribute [local irreducible] compare betti toHol

theorem period
    (x : (W.map Y).HN i) (y : (W.map Y).HB (Sp.pt κ) ℂ i)
    (z : W.HSh (an κ Y) ℂ i)
    (hz : Cell.Zig (W.mapS Y _ ℂ i y) z)
    (h : compare κ Y W i (W.mapN Y i x) = betti κ Y W i z) :
    (W.map Y).PeriodNRel κ i x y := by
  let e : ((W.map Y).HSh (SFT.anFunctor (Sp.pt κ)) ℂ i) ≃+ (W.HSh (an κ Y) ℂ i) :=
    ((topSites.pre _).constants ℂ).hpre Y W i
  obtain ⟨z, rfl⟩ := e.surjective z
  refine ⟨z, (Cell.zig_map_iff ..).mpr hz, ?_⟩
  refine (Cx.isoH (W.cohMapIso Y (Hol κ)) i).injective ?_
  exact (Cx.Hom.H_square (Cell.cohMapIso_nat Y _ (NtoHol κ)) i x).trans
    ((bridge κ Y W i (W.mapN Y i x) (e z) h).trans
      (Cx.Hom.H_square (Cell.cohMapIso_nat Y _ (toHol κ)) i z).symm)

end Fiber

namespace Disk

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  DR DMap.hcell hcoeff Disk.compare Fiber.compare

attribute [local instance] algScalar

open CategoryTheory.Functor (whiskerLeft)

variable (D : Disk)

abbrev sft := toSFT D.F D.h

def ev (z : D.U) {v : D.S.X.pt ℂ} (h : D.e z = v) :
    D.sft ⋙ SFT.anFunctor v ⟶ D.Z :=
  whiskerLeft D.sft <|
    whiskerLeft (SFT.anOver _) (Betti.SpaceOver.ev D.e z h)

abbrev B (W : Cell D.J) (i : ℤ) := (W.map D.sft).probeB D.e ℂ i

lemma mapS_evB {W : Cell D.J} {i : ℤ} (z : D.U) {v : D.S.X.pt ℂ}
    (h : D.e z = v) (x : D.B W i) :
    W.mapS D.sft _ ℂ i ((W.map D.sft).evB ℂ i D.e z h x) =
      W.natS ℂ i (D.ev z h) (W.mapS D.sft _ ℂ i x) :=
  W.mapS_natS D.sft ℂ i _ x

abbrev valPt := Sp.pt (RingHom.id ℂ)

structure Special where
  z : D.U
  u : LogSch.units (Sp ℂ) ⟶ D.S
  Y : D.J ⥤ SchFT ℂ
  a : DMap (Y ⋙ ofSFT _) D.F u
  c : SFT.CartNat u.hom Y D.sft
  hc : ∀ j, (c.app j).hom = (a.app j).hom.hom
  hz : u.hom.pt valPt = D.e z

namespace Special

variable {D} (s : D.Special)

def k : Fiber.an (.id _) s.Y ⟶ D.Z :=
  s.c.an s.hz ≫ D.ev s.z rfl

lemma k_val (j : D.J) (x : (Fiber.an (.id _) s.Y).obj j) :
    D.x (s.k.app j x) = (s.a.app j).hom.hom.pt x.val := by
  rw [← s.hc]; rfl

lemma compatible :
    D.L.Compatible s.k ((cmp (.id _) s.Y).comp s.a.plsMap.arrow) :=
  Anchors.compatible_cmp _ _ D.L s.a
    (by
      change (s.u.hom ≫ D.p.hom).pt valPt = D.pt
      rw [Scheme.pt.pt_comp, s.hz, D.e_base])
    s.k s.k_val

abbrev Q := fiber (.id _) s.Y

abbrev lift := s.compatible.lift

lemma comp_allows :
    (diffs D.F).Allows s.Q.absDiff (s.lift.comp D.unit.toMap) :=
  ((cmp_allows _ _).comp s.a.allows).congr s.compatible.lift_unit.symm

lemma lift_allows : D.relD.Allows s.Q.absDiff s.lift := by
  have h : D.absD.Allows s.Q.absDiff s.lift :=
    PLCoeffs.abs_allows s.compatible.lift_isHol
  intro j
  refine DiffSh.allows_join (h j) (DiffSh.allows_rel ?_ ?_)
  · exact fun b => (s.comp_allows j).const (DiffSh.rel_const _ b)
  · exact fun b => (s.comp_allows j).logConst (DiffSh.rel_logConst _ b)

def arrow : D.rel.Arrow (Fiber.fc (.id _) s.Y) :=
  s.lift_allows.map.arrow

lemma square :
    s.arrow.comp D.arrow =
      (Fiber.arrow (.id _) s.Y).comp s.a.formsMap.arrow :=
  (s.lift_allows.comp_congr D.allows s.comp_allows rfl).trans
    ((cmp_allows _ _).comp_congr s.a.allows s.comp_allows s.compatible.lift_unit.symm).symm

open HolRing

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.HolSheaf.sections_ext
    {X : Type} [TopologicalSpace X] [Plots X] {s t : (HolSheaf X).Sections}
    (h : ∀ x : X, value (s x ()) = value (t x ())) : s = t := by
  ext x
  exact (HolSheaf.regAt_values (s.isGlobal.regAt x)).2.symm.trans
    ((congrArg (holGerm x) (funext h)).trans (HolSheaf.regAt_values (t.isGlobal.regAt x)).2)

lemma scalar (j : D.J) (b : HolFunc D.U) :
    (s.lift.app j).ring.sections (D.scalar j b) =
      (s.Q.pl.obj j).A.holScalar (b s.z) := by
  refine HolSheaf.sections_ext (X := (s.Y.obj j).π.An valPt) (fun x => ?_)
  let A := (s.Q.pl.obj j).A
  let : CommRing (A.stalk x) := A.instCommRing x
  let : Algebra ℂ (A.stalk x) := s.Q.alg j x
  let : HolRing (A.stalk x) := s.Q.hol j x
  have h := @HolRing.IsHom.value_apply _ _ _ _ _ _ _ _ _ (s.compatible.lift_isHol j x)
  have hc := (value (A := HolSheaf ((s.Y.obj j).π.An valPt) x)).commutes (b s.z)
  exact (h _).trans ((D.value_scalar j b (s.k.app j x)).trans hc.symm)

lemma maps : D.c.Maps (Fiber.c (.id _) s.Y) (HolFunc.eval s.z).toRingHom s.arrow :=
  s.lift_allows.maps _ _ _ s.scalar

variable (W : Cell D.J) (i : ℤ)

def eval : D.H W i →ₛₗ[(HolFunc.eval s.z).toRingHom] Fiber.H (.id _) s.Y W i :=
  letI := D.c.scalar
  letI := (Fiber.c (.id _) s.Y).scalar
  { s.arrow.cx.hcell W i with map_smul' := s.maps.semilinear.hcell_smul W i }

lemma eval_compare (x : hcell D.F W i) :
    s.eval W i (D.compare W i x) = Fiber.compare (.id _) s.Y W i (s.a.hcell W i x) := by
  let := (constMap D.F D.α).scalar
  let := (Fiber.ac s.Y).scalar
  rw [D.compare_apply, Fiber.compare_apply, hcoeff_hcell D.α]
  have e := congrArg (fun q => q.cx.hcell W i) s.square
  simp only [CDGACoeffs.Arrow.comp_cx, Coeffs.Arrow.hcell_comp] at e
  exact DFunLike.congr_fun e (hcoeff D.F D.α W i x)

lemma eval_betti (x : W.HSh D.Z ℂ i) :
    s.eval W i (D.betti W i x) = Fiber.betti (.id _) s.Y W i
      ((topSites.preMap s.k).restrict W ℂ i x) := by
  have he : (HolFunc.eval s.z).toRingHom.toAddMonoidHom.comp
      (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom = AddMonoidHom.id ℂ :=
    AddMonoidHom.ext (HolFunc.eval s.z).commutes
  refine (s.maps.single_hcell W i ((Sites.Map.id _).contra W i
    (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom x)).trans ?_
  rw [← Sites.Map.contra_comp_apply, Sites.Map.id_comp, he, ← Sites.Map.restrict_eq]
  rfl

attribute [local irreducible] eval H betti Fiber.H Fiber.betti

lemma eval_expansion {ι : Type} [Fintype ι] (h : D.BC W i)
    (b : HBasis D.F D.α W i ι) (x : W.HSh D.Z ℂ i) :
    Fiber.compare (.id _) s.Y W i
        (∑ l, h.solution b x l s.z • s.a.hcell W i (b l)) =
      Fiber.betti (.id _) s.Y W i ((topSites.preMap s.k).restrict W ℂ i x) := by
  rw [← s.eval_betti, ← h.expansion b]
  simp only [map_sum, LinearMap.map_smulₛₗ, eval_compare]
  rfl

theorem period {ι : Type} [Fintype ι] (h : D.BC W i)
    (b : HBasis D.F D.α W i ι) (x : D.B W i) (x' : W.HSh D.Z ℂ i)
    (hx : Cell.Zig (W.mapS D.sft _ ℂ i x) x') :
    (W.map s.Y).PeriodNRel (.id _) i
      (∑ l, h.solution b x' l s.z • (W.mapN s.Y i).symm (s.a.hcell W i (b l)))
      ((W.cartAlong s.c).pullB ℂ i s.hz ((W.map D.sft).evB ℂ i D.e s.z rfl x)) := by
  apply Fiber.period _ _ _ _ _ _ ((topSites.preMap s.k).restrict W ℂ i x')
  · rw [Cell.Along.mapS_pullB_cartAlong, D.mapS_evB, ← LinearMap.comp_apply, ← Cell.natS_comp]
    exact hx.nat s.k
  · simp only [map_sum (W.mapN s.Y i), map_smul (W.mapN s.Y i),
      LinearEquiv.apply_symm_apply]
    exact s.eval_expansion W i h b x'

end Special

end Disk

end OAI.NumberTheory.Transcendence.Katz
