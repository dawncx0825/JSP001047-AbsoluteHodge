module
public import Geometry.Packets
public import Geometry.Sheets

/-! From dyadic tests and a constant subvariation to the fixed splitting.
No estimate is asserted here for the cohomology of a general family. -/

@[expose] public section
namespace AbsoluteHodge
open Matrix Set Filter Topology Metric OAI.NumberTheory.Transcendence
open MumfordTate.Spec MumfordTate.Spec.Patch Curves

variable {n : Type} [DecidableEq n] [Fintype n] {H : Type} [Group H]

def intOrbit (ρ : H →* GL n ℤ) (v : n → ℤ) : Set (n → ℤ) :=
  Set.range fun h => (ρ h).val *ᵥ v

theorem fixed_by_tests (ρ : H →* GL n ℤ) (v : n → ℤ) {m : ℕ}
    (T : Tests (Module.finrank ℚ_[2] (rowSpace (intOrbit ρ v))) m) :
    ∀ h : H, (ρ h).val *ᵥ v = v := by
  intro h
  have hv : v ∈ intOrbit ρ v := ⟨1,by simp⟩
  exact marked_rows_equal (S := intOrbit ρ v) ⟨h,rfl⟩ hv T.rank_le_one

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : baseOpen f}
    (X : Obs a n) (K : Type) [Field K] [Algebra K ℂ]

/-- A constant subvariation in a single marking. The fixed vectors have
a splitting through its two opposite filtration steps. -/
def ConstantPart (ρ : H →* GL n ℤ) (F : (Fin r → ℂ) → Filtration n)
    (p : ℝ → Fin r → ℂ) (x : Fin r → ℂ) (R : ℝ) : Prop :=
  ∃ U W : Submodule ℂ (n → ℂ),
    (∀ v : n → ℤ, (∀ h, (ρ h).val *ᵥ v = v) → (fun i => (v i : ℂ)) ∈ U ⊔ W) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) t, p s ∈ closedBall x R) →
      U ≤ F (p t) 0 ∧ ∀ w ∈ W, star w ∈ F (p t) 1

/-- The missing geometric and arithmetic input. Each path starts at a
nearby point of a sheet. Its integral loop action must admit the simultaneous
packet estimates and the fixed part must have constant filtration. -/
def PacketSheets : Prop :=
  ∀ (x : baseOpen f) (γ : πpath a x) (v : n → ℤ),
    (fun i => (v i : ℂ)) ∈ X.F x γ 0 →
    ∀ (F : (Fin r → ℂ) → Filtration n),
    Continues (fun y => X.F y) γ (fun z => F z.val) →
    ∀ I : Finset (Fin r), (∀ j ∈ I, x.val j ∈ range (algebraMap K ℂ)) →
    (¬ ∀ j, x.val j ∈ range (algebraMap K ℂ)) →
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ᶠ y in 𝓝 x.val, ∃ p : ℝ → Fin r → ℂ,
      Continuous p ∧ p 0 = y ∧ R < dist (p 1) x.val ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ I, p t i = x.val i) ∧
      ∃ (H : Type) (_ : Group H) (ρ : H →* GL n ℤ), ConstantPart ρ F p x.val R ∧
        ∃ m : ℕ, Nonempty (Tests (Module.finrank ℚ_[2] (rowSpace (intOrbit ρ v))) m)

theorem sheets_of_packets (h : PacketSheets X K) : FixedSheets X K := by
  classical
  intro x γ v hv hx F hc I hI hn
  choose u hu using hv
  have hU : IsOpen (baseOpen f) := isOpen_ne_fun f.continuous_eval continuous_const
  have := hU.locallyPathConnectedSpace
  have hp : ∀ᶠ z in 𝓝 x.val, X.B.Pure (F z) := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq,eventually_map]
    filter_upwards [hc.exists_eventually] with z hz
    obtain ⟨δ,hδ⟩ := hz
    rw [hδ.self]
    exact X.pure ..
  obtain ⟨D,hD,hd⟩ := nhds_basis_closedBall.mem_iff.mp hp
  have he : (fun i => (u i : ℂ)) = v := funext hu
  subst v
  filter_upwards [Ioc_mem_nhdsGT hD,h x γ u hx F hc I hI hn] with R hR htest
  apply htest.mono
  rintro y ⟨p,hp,h0,h1,hf,H,hH,ρ,⟨U,W,hfwd,hsub⟩,m,⟨T⟩⟩
  obtain ⟨b,hb,c,hc',e⟩ := Submodule.mem_sup.mp (hfwd u (fixed_by_tests ρ u T))
  refine ⟨p,hp,h0,h1,hf,b,?_⟩
  intro t ht htp
  obtain ⟨hU',hW⟩ := hsub t ht htp
  have hpur := hd (closedBall_subset_closedBall hR.2 (htp t ⟨ht.1,le_rfl⟩))
  refine ⟨hU' hb,fun z hz => ?_⟩
  have hz' : X.B.model.h z c = 0 :=
    hpur.orth (p := 0) (by simpa using hW c hc') z hz
  rw [← e,map_add,hz',add_zero]

end AbsoluteHodge
