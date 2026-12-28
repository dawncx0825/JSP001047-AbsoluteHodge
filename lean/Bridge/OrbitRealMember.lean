module
public import Bridge.OrbitRealCentered

/-! The centered family supplies a slice on any parameter scheme in
the chosen good open. A cycle is contained in the distinguished member
as soon as its restriction of the seed section vanishes. The slice
construction is adapted from FamTrial.pull_data and FamArc.slice. -/
@[expose] public noncomputable section
set_option maxHeartbeats 800000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits SFT
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    {T : Scheme.{0}} {Y Z : SFT T} {y : Y.X ⟶ A.S.X}

theorem data {u : T ⟶ P σ} (sq : IsPullback y Y.π A.f u)
    (safe : ∀ t, IsUnit (Sp.raw D.q (u t))) :
    Y.π.SNC (fun j => (F.D j).comap (y ≫ A.p)) ∧ ∀ z, Y.π.rdim z = F.r := by
  have hg (z : Y.X) := D.regular (y z) (by rw [← Scheme.Hom.comp_apply,sq.w]; exact safe _)
  refine ⟨Scheme.Hom.snc_iff.mpr (fun z => ?_),fun z =>
    ((hg z).1.smoothAt.rdim_baseChange sq).trans (hg z).2⟩
  simpa only [Scheme.IdealSheafData.comap_comp] using (hg z).1.baseChange sq

section
variable [Analytic.Connectivity] [AnalyticMoves]

def slice {u : T ⟶ P σ} (sq : IsPullback y Y.π A.f u)
    (safe : ∀ t, IsUnit (Sp.raw D.q (u t))) : D.family.Slice Y where
  g := ⟨fun t => ⟨P.coordinates σ (u.pt t),(D.mem_good _).mpr (safe _)⟩,
    ((P.coordinates σ).continuous.comp u.continuous_pt).subtype_mk _⟩
  map := y
  bij t := by
    have ht := sq.bijOn_pt t
    refine ⟨fun x hx => ?_, fun _ hx _ hy e => ht.2.1 hx hy (congrArg Subtype.val e), fun z hz => ?_⟩
    · exact congrArg (P.coordinates σ) (ht.1 hx)
    · obtain ⟨x,hx,ex⟩ := @ht.2.2 z.val ((P.coordinates σ).injective hz)
      exact ⟨x,hx,Subtype.ext ex⟩
  closed := by
    have := (A.pull_eqn _ sq).closed
    simpa [prod.lift_fst,prod.lift_snd] using! (inferInstance :
      IsClosedImmersion (prod.lift (y ≫ A.p) Y.π ≫ (prod.braiding _ _).hom))
  snc := (D.data sq safe).1
  smooth := (D.data sq safe).1.smooth
  dim := (D.data sq safe).2

end

variable {E : T ⟶ Sp ℚ} (sq : IsPullback y Y.π A.f (E ≫ D.zero))

include sq in
theorem cycle (z : Z.X ⟶ F.X.X) (hg : z.rawMap A.g = 0) :
    ∃ i : Z ⟶ Y, i.hom ≫ y ≫ A.p = z := by
  let a := prod.lift z (Z.π ≫ E ≫ D.zero)
  have raw : a.rawMap (A.toSeed.equation prod.fst prod.snd P.s (P.t σ)) = 0 := by
    rw [Seed.equation,Seed.rawMap_eqn]
    simp only [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,a,
      prod.lift_fst,prod.lift_snd,map_one]
    simp [Seed.eqn,Scheme.Hom.comp_rawMap,D.coord,D.last,hg]
  obtain ⟨b,hb⟩ := A.equation.lift a raw
  have h : b ≫ A.f = Z.π ≫ E ≫ D.zero := by simpa [a] using hb =≫ prod.snd
  refine ⟨⟨sq.lift b Z.π h,sq.lift_snd ..⟩,?_⟩
  change sq.lift b Z.π h ≫ y ≫ A.p = _
  rw [sq.lift_fst_assoc]
  simpa [a] using hb =≫ prod.fst

theorem coord_zero (z : (Sp ℚ).pt ℂ) : P.coordinates σ (D.zero.pt z) = 0 := by
  apply Prod.ext
  · funext i
    rw [P.coordinates_s,Scheme.pt.eval_pt,D.coord,map_zero]
    rfl
  · rw [P.coordinates_t,Scheme.pt.eval_pt,D.last,map_zero]
    rfl

theorem zero_mem : 0 ∈ D.good := by
  rw [← D.coord_zero ratCx,D.mem_good]
  exact D.at_zero _

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
