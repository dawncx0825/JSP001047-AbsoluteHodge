module
public import Bridge.OrbitRealApplication

/-! A horizontal system of arbitrary finite length on a projective
base. Its pullback augments the SNC system of a product family. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence MumfordTate.M

variable {X : SchFT ℚ} {ι κ : Type} {D : ι → X.X.IdealSheafData}

theorem downstairs [IsProjective X.π] (sn : X.π.SNC D) (d : ℕ) :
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

variable {F : Farm} {p : F.X.X ⟶ X.X} {H : κ → F.X.X.IdealSheafData}
    {U : F.X.X.IdealSheafData} {d : ℕ}

theorem upstairs (sn : p.SNC H)
    {e : Fin F.n ⊕ Unit → ι ⊕ κ} (he : Function.Injective e)
    (link : ∀ i, Sum.elim F.D (fun _ : Unit => U) i =
      Sum.elim (fun i => (D i).comap p) H (e i))
    {T : Fin d → X.X.IdealSheafData} (h : X.π.SNC (Sum.elim D T)) :
    F.X.π.SNC (Sum.elim F.D (Option.elim · U (fun j => (T j).comap p))) := by
  let a : ι ⊕ κ → (ι ⊕ Fin d) ⊕ κ := Sum.map Sum.inl id
  let b : Fin F.n ⊕ Option (Fin d) → (Fin F.n ⊕ Unit) ⊕ Fin d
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
      Sum.elim F.D (fun _ : Unit => U) i := by
    rw [link]
    cases e i <;> rfl
  rw [Subsingleton.elim F.X.π (p ≫ X.π)]
  convert (sn.comp h).restrict (hu.comp hb) using 1
  funext i
  rcases i with (i | _ | i)
  · exact (key (.inl i)).symm
  · exact (key (.inr ())).symm
  · rfl

end AbsoluteHodge.Bridge.Disk.Layers
