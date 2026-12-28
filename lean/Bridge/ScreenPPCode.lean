module
public import Bridge.ScreenPPStage
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Convergence

/-! The Puiseux code is the unique element taking the transported frame
to the requested mark. A change of mark acts by left translation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open HodgeBounds Filter _root_.Topology MarkedSystems Puiseux Metric

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Algebra.Etale A B] {s t : Setting A}
    {σ : ℂ →+* ℂ} {u v w : B →+* ℂ}

lemma follows_unique {x : A →+* ℂ} (hx : s.Reports x)
    (h : Follows s t σ u v) (h' : Follows s t σ u w) : v = w := by
  obtain ⟨e,f,hf,ef,vf⟩ := h
  obtain ⟨d,g,hg,eg,wg⟩ := h'
  have eq : Same e f d g := (solution_eq_iff hx hf
    (show Emits s e f u from ef) hg (show Emits s d g u from eg)).mp rfl
  have av : Emits t e ((LaurentSeries.mapHom σ).comp f) v := vf
  exact (av.move ((same_map_iff σ).mpr eq)).unique wg

lemma unique_turn {G : Type} [Group G] (T : Torsor A G)
    (u v : T →+* ℂ) (h : Conjugate s t σ)
    (hs : s.Reports (u.comp (algebraMap A T))) (ht : t.Reports (v.comp (algebraMap A T))) :
    ∃! g, ∃ x, Follows s t σ u x ∧ T.push g x = v := by
  let us : Sol (u.comp (algebraMap A T)) T := ⟨u,fun _ => rfl⟩
  let vs : Sol (v.comp (algebraMap A T)) T := ⟨v,fun _ => rfl⟩
  obtain ⟨e,f,hf,ef⟩ := exists_branch hs us
  obtain ⟨x,hx⟩ := (hf.map h).emits ht
  have follows : Follows s t σ u x.toRingHom := ⟨e,f,hf,ef,hx⟩
  obtain ⟨g,hg⟩ := (T.bijective_pushSol x).surjective vs
  refine ⟨g,⟨x.toRingHom,follows,congrArg Sol.toRingHom hg⟩,?_⟩
  rintro g' ⟨y,hy,hg'⟩
  rw [follows_unique hs hy follows] at hg'
  apply (T.bijective_pushSol x).injective
  rw [hg]
  exact Sol.ext fun b => DFunLike.congr_fun hg' b

end

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {m : Stage V}
    {i : I} {p : a.Choice i} {j : V.J} {n : ℕ} {u : ℂ × ℂ}
    {y y' : (V.f j).P.Y} (b : a.SectorChart j n)

lemma sends_unique (ha : a.AdmissibleStage m) (hu : u ∈ pod m.size m.r)
    (hy : a.At p j u.1 (q u.2) y) :
    ∃! g, b.Sends p u.1 u.2 y g := by
  obtain ⟨Y,hY,rfl⟩ := ha.reel hu hy
  have un := unique_turn ((V.f j).levels n) b.frame ((a.stop p).fr j n (Y (0,u.2)))
    (Hour.setting_conjugate p j b.z u.2) b.reports
    (ha.report p j u.2 hu.2 _ (hY.located _ (pod_zero hu)) n)
  obtain ⟨g,hg,uniq⟩ := un
  exact ⟨g,(hY.sends b hu g).mpr hg,fun g' hg' => uniq g' ((hY.sends b hu g').mp hg')⟩

lemma sends_code (ha : a.AdmissibleStage m) (hu : u ∈ pod m.size m.r)
    (hy : a.At p j u.1 (q u.2) y) : b.Sends p u.1 u.2 y (b.code p u.1 u.2 y) :=
  Classical.epsilon_spec (sends_unique b ha hu hy).exists

lemma code_eq (ha : a.AdmissibleStage m) (hu : u ∈ pod m.size m.r)
    (hy : a.At p j u.1 (q u.2) y) {g} (h : b.Sends p u.1 u.2 y g) :
    b.code p u.1 u.2 y = g :=
  (sends_unique b ha hu hy).unique (sends_code b ha hu hy) h

lemma code_change (ha : a.AdmissibleStage m) (hu : u ∈ pod m.size m.r)
    (hy : a.At p j u.1 (q u.2) y) (e : (V.f j).P.co y = (V.f j).P.co y') :
    b.code p u.1 u.2 y' = (V.f j).turn n y y' e * b.code p u.1 u.2 y :=
  code_eq b ha hu (e.symm.trans hy) (ha.sends_change hu hy e (sends_code b ha hu hy))

lemma static_code (ha : a.AdmissibleStage m) (hu : u ∈ pod m.size m.r)
    (static : ∀ t z, V.flow t z = t)
    (hy : a.At p j u.1 (q u.2) y) {g x}
    (hx : b.Arrives p u.2 x) (move : ((V.f j).levels n).push g x = (a.stop p).fr j n y) :
    b.code p u.1 u.2 y = g := by
  refine code_eq b ha hu hy ⟨ContinuousMap.const _ y,rfl,?_,x,hx,move⟩
  intro s
  simpa only [Hour.At, Hour.place, static,ContinuousMap.const_apply] using hy

end AbsoluteHodge.Bridge.PP
