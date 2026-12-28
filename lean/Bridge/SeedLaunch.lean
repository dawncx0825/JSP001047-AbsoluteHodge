module
public import Bridge.SeedTwin
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.TwoSheetReturns
import Bridge.SeedNeighborhood
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.MarkedPaths
import Mathlib.Analysis.SpecificLimits.Basic

/-! Mark both sheets on a common subsequence approaching the anchor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems SeedRetention

private theorem diagonal {P : ℝ → ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P ε n) :
    ∃ (u : ℕ → ℕ) (δ : ℕ → ℝ), StrictMono u ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ i, P (δ i) (u i) := by
  let δ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN using fun i => eventually_atTop.mp (h (δ i) (by unfold δ; positivity))
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0) (fun i a => a + 1 + N (i + 1))
  refine ⟨u,δ,strictMono_nat_of_lt_succ ?_,ht,fun i => hN i (u i) ?_⟩
  · intro i
    change u i < u i + 1 + N (i + 1)
    omega
  · cases i with
    | zero => exact le_rfl
    | succ i => exact Nat.le_add_left ..

private theorem step_data {ι σ : Type} [Fintype ι] [Fintype σ]
    {idx : σ → ι} {W : Hall} {g : ι → W.A} {e : Equations idx} {k q err ε : ℝ}
    (d : TwinStep g e k q err ε) (p : Pass d.Z W) (l : Link d.Z σ)
    (hp : p.toHom = d.u) (hl : l.surface = d.t) :
    ∃ c : Couple W g idx, c.toPair = (⟨d.Z,p,l⟩ : Pair W σ) ∧
      c.Cheap q ∧ c.Near err ∧ c.link.fine.r = Real.exp (-k) ∧
      c.link.fine.disk = omega ((W.a ∘ g) ∘ idx) k := by
  have hf : l.fine.surface = d.t.fine := congrArg Twin.fine hl
  have hc : l.coarse.surface = d.t.coarse := congrArg Twin.coarse hl
  have hψ : p.ψ = d.u.ψ := congrArg Hom.ψ hp
  have hcenter : l.fine.center = W.a ∘ g ∘ idx := (congrArg Disk.center hf).trans d.center
  have hr : l.fine.r = Real.exp (-k) := (congrArg Disk.r hf).trans d.radius
  let c : Couple W g idx := {
    Z := d.Z
    pass := p
    link := l
    e := e
    base := by rw [hp]; exact d.base
    fine_on := by rw [hf,hψ]; exact d.fine_on
    coarse_on := by rw [hc,hψ]; exact d.coarse_on
    center := hcenter }
  refine ⟨c,rfl,⟨d.bounded,d.field,?_⟩,?_,hr,?_⟩
  · change Gaussian q l.coarse.surface.center l.coarse.surface.r
    rw [hc]
    exact d.gaussian
  · change ∀ z ∈ l.fine.surface.ball, ‖p.toHom.pt (l.fine.surface.pt z) ∘ g - W.a ∘ g‖ ≤ err
    rw [hf,hp]
    exact d.near
  · change Metric.ball l.fine.center l.fine.r = _
    rw [hcenter,hr]
    rfl

/-- Coherent marking and packet estimates along a dyadic subsequence. -/
theorem launch_of_twins (win : WindowComplex)
    (twins : ∀ {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι}
      {W : Hall} {g : ι → W.A}, Generates W g →
      ∀ {K : Stage} {κ : ℝ} {e : ℕ → Equations idx}, Seed K (W.a ∘ g) κ e →
        ∃ q err : ℕ → ℝ, K.Little q ∧ K.Faint err ∧ ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, Nonempty (TwinStep g (e n) (K.k n) (q n) (err n) ε)) :
    Launch := by
  intro W ι _ g hg i hi
  obtain ⟨m,idx,hi0,K,κ,ξ,e,err₀,hfd⟩ := fine_data (W.a ∘ g) i hi
  obtain ⟨η,hη0,hηξ⟩ := exists_between hfd.exponent.1
  have hpkt := hfd.packets win (η := η) ⟨hη0,hηξ⟩
  obtain ⟨q,err,hq,herr,htwins⟩ := twins hg hfd.seed
  obtain ⟨u,δ,hu,hδ,hs⟩ := diagonal (fun ε hε => (htwins ε hε).and hpkt)
  let d (j : ℕ) := Classical.choice (hs j).1
  have close : ∀ U ∈ 𝓝 W.a, ∀ᶠ j in atTop, Set.MapsTo (d j).u.pt (d j).t.image U := by
    intro U hU
    obtain ⟨r,hr,h⟩ := generators_nhds hg hU
    filter_upwards [hδ.eventually (gt_mem_nhds hr)] with j hj
    exact fun x hx => h _ (((d j).close x hx).trans hj)
  obtain ⟨p,l,hpl,hcl⟩ := MarkLinks.of_prerequisites
    (fun j => (d j).u) (fun j => (d j).t) close
  choose c hc cheap near radius disk using
    fun j => step_data (d j) (p j) (l j) (hpl j).1 (hpl j).2
  let K' := K.reindex u hu.tendsto_atTop
  have hq' : K'.Little (q ∘ u) := fun ε hε => hu.tendsto_atTop.eventually (hq ε hε)
  have herr' : K'.Faint (err ∘ u) := fun t ht => hu.tendsto_atTop.eventually (herr t ht)
  refine ⟨m,idx,hi0,c,K',κ,η,?_,fun j => hfd.dyadic (u j),hfd.increasing.comp hu,?_⟩
  · refine ⟨hg,hfd.seed.inj,?_,⟨q ∘ u,hq',cheap⟩,⟨err ∘ u,herr',near⟩,radius,
      hfd.seed.mem,⟨hη0,hηξ.trans hfd.exponent.2⟩,fun j => hfd.seed.sep (u j),?_⟩
    · intro V hv
      filter_upwards [hcl V hv] with j hj
      rw [hc j]
      exact hj
    · intro j
      rw [disk j]
      exact (hs j).2.1
  · intro j
    rw [disk j]
    obtain ⟨ρ,hρ,_,hp⟩ := (hs j).2.2
    exact ⟨ρ,hρ,hp⟩

end AbsoluteHodge.Bridge
