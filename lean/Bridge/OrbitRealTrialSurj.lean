module
public import Bridge.OrbitRealTrial

/-! Every cultivated pencil has its total middle cohomology generated
by the projective ambient variety. The chosen good parameter set need
not contain the center used to prove this. -/
@[expose] public noncomputable section
set_option maxHeartbeats 800000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti WeakLefschetz

variable {F : Farm} {σ : Type} [Fintype σ] (A : Trial F σ)

theorem trial_surj [Analytic.Connectivity] [AnalyticMoves] [Purity] [AnRegular]
    (wl : Boundary) :
    Function.Surjective (pullH ℚ (A.family.p.an ratCx) F.r) := by
  obtain ⟨I,hg,snc⟩ := A.transverse
  obtain ⟨u,p,hp,sq⟩ := central_square A hg
  let f : C((F.X.closedSub I).pt ratCx,A.family.total) :=
    ⟨fun z => ⟨p.pt z.val,Subsingleton.elim ..⟩,
      (p.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩
  refine onto_any wl snc (affine_seed A hg) f ?_ (P.coordinates σ (u.pt ratCx)) ?_
  · apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change A.p.pt (p.pt z.val) = _
    rw [← Scheme.pt.pt_comp,hp]
    rfl
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact congrArg (P.coordinates σ) ((sq.bijOn_pt ratCx).1 y.property)
  · intro hx
    obtain ⟨y,hy,ey⟩ := @(sq.bijOn_pt ratCx).2.2 x.val ((P.coordinates σ).injective hx)
    exact ⟨⟨y,hy⟩,Subtype.ext ey⟩

end AbsoluteHodge.Bridge.Disk.Ambient
