module
public import Bridge.OrbitRealFront

/-! A measuring farm with a marked pencil and two disjoint horizontal
levels, attached to an arbitrary even-dimensional front. -/
@[expose] public noncomputable section
set_option maxHeartbeats 640000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz

variable {d : ℕ} (F : Front d)

def iso : F.pad.A ≅ F.A.prod (Gm ℚ) := extensionIso F.X F.U
def isoW : F.pad.X.openSub F.pad.W ≅ F.T.prod (Gm ℚ) := extensionIso F.X F.W
def product : F.pad.X.X ≅ F.X.X ⨯ PSpace (Fin 2) := Iso.refl _

theorem degree : F.pad.r = 2*d := rfl

theorem left_marker : panel (F := F.pad) (X := F.X) F.product a₁ = oneS F.X.X := by
  change prod.lift (𝟙 F.X.X) (F.X.π ≫ a₁) ≫ 𝟙 _ = _
  rw [Category.comp_id,oneS_eq]

theorem right_marker : panel (F := F.pad) (X := F.X) F.product a₂ = twoS F.X.X := by
  change prod.lift (𝟙 F.X.X) (F.X.π ≫ a₂) ≫ 𝟙 _ = _
  rw [Category.comp_id,twoS_eq]

def enlarge : Fin F.pad.n ⊕ Unit ≃ Fin F.n ⊕ (Fin 2 ⊕ Unit) :=
  (Equiv.sumCongr F.index.symm (Equiv.refl Unit)).trans (Equiv.sumAssoc _ _ _)

theorem markers (i : Fin F.pad.n ⊕ Unit) :
    Sum.elim F.pad.D (fun _ : Unit => doubleIdeal F.X.X) i =
      Sum.elim (fun k => (F.D k).comap (ProjectiveLine.π F.X.X))
        (Sum.elim (centerIdeal F.X.X) (fun _ : Unit => doubleIdeal F.X.X)) (F.enlarge i) := by
  rcases i with i|i
  · change Sum.elim _ _ (F.index.symm i) = Sum.elim _ _
      (Equiv.sumAssoc _ _ _ (.inl (F.index.symm i)))
    cases F.index.symm i <;> rfl
  · rfl

theorem tests (wl : Boundary) :
    Nonempty (Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d) := by
  obtain ⟨c,ho,hc⟩ := union_open (sep F.X.X)
  have hp : project (F := F.pad) (X := F.X) F.product = ProjectiveLine.π F.X.X :=
    Category.id_comp _
  refine @prepare F.pad F.X (PSpace (Fin 2)) F.product a₁ a₂ (Fin F.n) (Fin 2 ⊕ Unit) F.D
    (Sum.elim (centerIdeal F.X.X) (fun _ : Unit => doubleIdeal F.X.X))
    (doubleIdeal F.X.X) d F.degree wl F.snc ?_ F.enlarge F.enlarge.injective ?_ c ho ?_ ?_
  · rw [hp]
    exact line_snc F.X.X F.X.π
  · rw [hp]
    exact F.markers
  · rw [left_marker]
    exact hc
  · rw [right_marker]
    change doubleIdeal F.X.X ≤ (twoS F.X.X).ker
    rw [doubleIdeal,mul_comm]
    exact ker_union_le

end AbsoluteHodge.Bridge.Disk.Layers.Front
