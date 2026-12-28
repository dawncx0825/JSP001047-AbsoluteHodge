module
public import Bridge.OrbitRealCrossing

/-! Restrict the complete-intersection arrangement to one of two
horizontal levels. A component of the distinguished divisor is enough. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence MumfordTate.M

variable {F : Farm} {X : SchFT ℚ} {B : Scheme.{0}} (α : F.X.X ≅ X.X ⨯ B)
    {d : ℕ} {U : F.X.X.IdealSheafData} {T : Fin d → F.X.X.IdealSheafData}
    {W : Option (Fin d) → F.X.X.IdealSheafData}

def panel (s : Sp ℚ ⟶ B) : X.X ⟶ F.X.X :=
  prod.lift (𝟙 X.X) (X.π ≫ s) ≫ α.inv

theorem level_snc (sn : F.X.π.SNC (Sum.elim (Sum.elim F.D (Option.elim · U T)) W))
    {p : X.X ⟶ F.X.X} (c : X.X ⟶ U.subscheme) [IsOpenImmersion c]
    (e : c ≫ U.subschemeι = p) :
    X.π.SNC (Sum.elim (fun i => (T i).comap p) (fun i => (W (some i)).comap p)) := by
  let a : Unit → (Fin F.n ⊕ Option (Fin d)) ⊕ Option (Fin d) := fun _ => .inl (.inr none)
  let b : Fin d ⊕ Fin d → (Fin F.n ⊕ Option (Fin d)) ⊕ Option (Fin d) :=
    Sum.map (fun i => .inr (some i)) some
  have hb : Function.Injective b := Sum.map_injective.mpr
    ⟨Sum.inr_injective.comp (Option.some_injective _),(Option.some_injective _)⟩
  have hne (i j) : a i ≠ b j := by cases j <;> simp [a,b]
  have h := sn.stratum_range (Function.injective_of_subsingleton a) hb hne
    (i := U.subschemeι) (by simp [a])
  have he : c ≫ U.subschemeι ≫ F.X.π = X.π := Subsingleton.elim ..
  have hc := h.precomp c
  rw [he] at hc
  convert hc using 1
  funext i
  cases i <;> simp [b,← comap_comp,e]

theorem level_zero {σ : Type} [Fintype σ] {A : Cultivation.Trial F σ}
    (g : Contains (Option.elim · U T) A W) (p : X.X ⟶ F.X.X)
    (hp : U ≤ p.ker) {Z : SchFT ℚ} (z : Z ⟶ X)
    (hz : ∀ i, (T i).comap p ≤ z.hom.ker ∨ (W (some i)).comap p ≤ z.hom.ker) :
    (z.hom ≫ p).rawMap A.g = 0 := by
  apply g
  rintro (_|i)
  · exact Or.inl (hp.trans (Scheme.Hom.le_ker_comp _ _))
  · rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,le_map_iff_comap_le]
    exact hz i

end AbsoluteHodge.Bridge.Disk.Layers
