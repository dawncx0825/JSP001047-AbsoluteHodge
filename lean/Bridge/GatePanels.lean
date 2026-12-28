module
public import Bridge.GateCrossing

/-! Horizontal divisors and their pullbacks along the relative line.
Adapted from OrbitRealHorizontal and OrbitRealLayerSlice. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [Field K]
variable {X : SchFT K} {ι κ : Type} {D : ι → X.X.IdealSheafData}

theorem downstairs [Infinite K] [IsProjective X.π] (sn : X.π.SNC D) (d : ℕ) :
    ∃ T : Fin d → X.X.IdealSheafData, X.π.SNC (Sum.elim D T) ∧
      ∀ i, IsAffineOpen (T i).support.compl := by
  have := IsProjective.isProper X.π
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨η,_,s,hs,hj⟩ := system _ hL
  obtain ⟨c,T,_,h,e⟩ := rows (ι := Fin d) (η := fun _ => η) (L := fun _ => L)
    X.π (fun _ => s) sn (fun _ => hs) (fun _ => hj)
    (Q := fun _ => True) (.of_forall fun _ => trivial)
  refine ⟨T,h,fun i => ?_⟩
  have eq : Scheme.Hom.IsHypersurface (X.closedImm (T i)).hom
      (row (η := fun _ : Fin d => η) X.π (fun _ => s) c i) :=
    ⟨inferInstance,by rw [ker_closedImm];exact e i⟩
  rw [← X.ker_closedImm (T i),eq.compl]
  exact hL.isAmple.isAffineOpen X.π (X.π.reg_sum_spCoord hs _)

variable {G : SchFT K} {μ : Type} {R : μ → G.X.IdealSheafData} {p : G.X ⟶ X.X} {H : κ → G.X.IdealSheafData}
    {U : G.X.IdealSheafData} {d : ℕ}

theorem upstairs (proj : p ≫ X.π = G.π) (sn : p.SNC H)
    {e : μ ⊕ Unit → ι ⊕ κ} (he : Function.Injective e)
    (link : ∀ i, Sum.elim R (fun _ : Unit => U) i =
      Sum.elim (fun i => (D i).comap p) H (e i))
    {T : Fin d → X.X.IdealSheafData} (h : X.π.SNC (Sum.elim D T)) :
    G.π.SNC (Sum.elim R (Option.elim · U (fun j => (T j).comap p))) := by
  let a : ι ⊕ κ → (ι ⊕ Fin d) ⊕ κ := Sum.map Sum.inl id
  let b : μ ⊕ Option (Fin d) → (μ ⊕ Unit) ⊕ Fin d
    | .inl i => .inl (.inl i)
    | .inr none => .inl (.inr ())
    | .inr (some i) => .inr i
  have hb : Function.Injective b := by
    rintro (i | _ | i) (j | _ | j) <;> simp [b]
  have ha : Function.Injective a :=
    Sum.map_injective.mpr ⟨Sum.inl_injective,Function.injective_id⟩
  have hu : Function.Injective (Sum.elim (a ∘ e) (fun i : Fin d => Sum.inl (.inr i))) := by
    apply Sum.elim_injective.mpr
    refine ⟨ha.comp he,Sum.inl_injective.comp Sum.inr_injective,?_⟩
    intro i j
    simp only [Function.comp_apply]
    cases e i <;> simp [a]
  have key (i) : Sum.elim (fun j => (Sum.elim D T j).comap p) H (a (e i)) =
      Sum.elim R (fun _ : Unit => U) i := by
    rw [link]
    cases e i <;> rfl
  rw [← proj]
  convert (sn.comp h).restrict (hu.comp hb) using 1
  funext i
  rcases i with (i | _ | i)
  · exact (key (.inl i)).symm
  · exact (key (.inr ())).symm
  · rfl


theorem level_snc {T : Fin d → G.X.IdealSheafData}
    {W : Option (Fin d) → G.X.IdealSheafData} (sn : G.π.SNC (Sum.elim (Sum.elim R (Option.elim · U T)) W))
    {p : X.X ⟶ G.X} (c : X.X ⟶ U.subscheme) [IsOpenImmersion c]
    (e : c ≫ U.subschemeι = p) (hov : p ≫ G.π = X.π) :
    X.π.SNC (Sum.elim (fun i => (T i).comap p) (fun i => (W (some i)).comap p)) := by
  let a : Unit → (μ ⊕ Option (Fin d)) ⊕ Option (Fin d) := fun _ => .inl (.inr none)
  let b : Fin d ⊕ Fin d → (μ ⊕ Option (Fin d)) ⊕ Option (Fin d) :=
    Sum.map (fun i => .inr (some i)) some
  have hb : Function.Injective b := Sum.map_injective.mpr
    ⟨Sum.inr_injective.comp (Option.some_injective _),(Option.some_injective _)⟩
  have hne (i j) : a i ≠ b j := by cases j <;> simp [a,b]
  have h := sn.stratum_range (Function.injective_of_subsingleton a) hb hne
    (i := U.subschemeι) (by simp [a])
  have he : c ≫ U.subschemeι ≫ G.π = X.π := by rw [← Category.assoc,e,hov]
  have hc := h.precomp c
  rw [he] at hc
  convert hc using 1
  funext i
  cases i <;> simp [b,← comap_comp,e]


#print axioms downstairs
#print axioms upstairs
#print axioms level_snc
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
