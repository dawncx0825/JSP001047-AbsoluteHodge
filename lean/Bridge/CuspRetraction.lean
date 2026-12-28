module

public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormHomotopy
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Reg

/-! A local holomorphic retraction and a smooth homotopy relative to the
embedded locus. The paths are allowed to leave the source of the local
retraction, so a single ambient chart suffices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic AlgebraicGeometry CategoryTheory
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 2100000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {f : C(D,X)}

structure Retraction (f : C(D,X)) (U : Opens X) where
  r : X → D
  hol : HolOn r U
  left : ∀ z, f z ∈ U → r (f z) = z
  F : ℝ × X → X
  hom : Cylinder U ⊤ 0 1 F
  start : EqOn (fun x => F (0,x)) (f ∘ r) U
  finish : EqOn (fun x => F (1,x)) id U
  fix : ∀ z, f z ∈ U → ∀ t, F (t,f z) = f z

theorem exists_retraction [CManifold X] (h : HolEmbedding f) (z : D) :
    ∃ U : Opens X, f z ∈ U ∧ Nonempty (Retraction f U) := by
  obtain ⟨r,hr,er⟩ := (h.holImmersion z).exists_retract
  have h0 : r (f z) = z := er.self_of_nhds
  have left : ∀ᶠ x in 𝓝 (f z), ∀ a, f a = x → r (f a) = a := by
    change ∀ᶠ a in 𝓝 z, r (f a) = a at er
    rwa [h.isEmbedding.nhds_eq_comap,Filter.eventually_comap] at er
  obtain ⟨n,e,he⟩ := CManifold.exists_dim (f z)
  let L : ℝ × X → Cn n := fun v => e (f (r v.2)) + v.1 • (e v.2 - e (f (r v.2)))
  let G : ℝ × X → X := e.symm ∘ L
  have hs (t : ℝ) : SmoothAt G (t,f z) := by
    have h₁ : SmoothAt (r ∘ Prod.snd) (t,f z) :=
      hr.smoothAt.comp (f := Prod.snd) (x := (t,f z)) regAt_snd
    have h₂ : SmoothAt (f ∘ (r ∘ Prod.snd)) (t,f z) :=
      (h.holAt _).smoothAt.comp (f := r ∘ Prod.snd) (x := (t,f z)) h₁
    have ha : SmoothAt (fun v : ℝ × X => e (f (r v.2))) (t,f z) :=
      (e.smoothAt (by simpa only [h0] using he : f (r (f z)) ∈ e.source)).comp
        (f := f ∘ (r ∘ Prod.snd)) (x := (t,f z)) h₂
    have hb : SmoothAt (fun v : ℝ × X => e v.2) (t,f z) := (e.smoothAt he).comp (f := Prod.snd) (x := (t,f z)) regAt_snd
    have hl : SmoothAt L (t,f z) := ha.add (regAt_fst.smul (hb.sub ha))
    have ht : L (t,f z) ∈ e.target := by simpa [L,h0] using e.map_source he
    exact (e.symm.smoothAt ht).comp (f := L) (x := (t,f z)) hl
  have hu : ∀ᶠ x in 𝓝 (f z), ∀ t ∈ uIcc (0:ℝ) 1, SmoothAt G (t,x) :=
    eventually_on_fiber (P := fun v => SmoothAt G v) isCompact_uIcc
      (fun t _ => (hs t).eventually)
  have hfr : ∀ᶠ x in 𝓝 (f z), f (r x) ∈ e.source :=
    ((h.holAt _).continuousAt.comp hr.continuousAt).eventually
      (e.open_source.eventually_mem (by simpa only [Function.comp_apply,h0] using he))
  obtain ⟨U,hU,hall⟩ := TopSite.exists_open_forall
    (hr.eventually.and (left.and (hu.and (hfr.and (e.open_source.eventually_mem he)))))
  refine ⟨U,hU,⟨r,fun x hx => (hall x hx).1,fun a ha => (hall _ ha).2.1 a rfl,
    G,fun t ht x hx => ⟨(hall x hx).2.2.1 t ht,trivial⟩,?_,?_,?_⟩⟩
  · intro x hx
    simp [G,L,e.left_inv (hall x hx).2.2.2.1]
  · intro x hx
    simp [G,L,e.left_inv (hall x hx).2.2.2.2]
  · intro a ha t
    simp [G,L,(hall _ ha).2.1 a rfl,e.left_inv (hall _ ha).2.2.2.2]

theorem exists_an_retraction {S : Scheme.{0}} {A B : SFT S}
    [Smooth A.π] [Smooth B.π] (s : S.pt ℂ) (b : B ⟶ A) [IsClosedImmersion b.hom]
    (z : B.pt s) :
    ∃ U : Opens (A.pt s), b.an s z ∈ U ∧ Nonempty (Retraction (b.an s) U) :=
  exists_retraction (b.hom.holEmbedding_an b.over) z

#print axioms exists_an_retraction
end AbsoluteHodge.Bridge.Disk.Shore.Compact
