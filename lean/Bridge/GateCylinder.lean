module
public import Bridge.GateSelect
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! The two distinguished levels are 1 and 2 in the actual
compactified cylinder. The center is supported at 0 and infinity. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [Field K]
open ProjectiveLine
variable [Algebra ℚ K] (s : K →+* ℂ) (M : AffineCompactification K)

theorem cylinder [PathConnectedSpace (M.U.pt (Sp.pt s))]
    {a : ℕ} (ha : 0 < a) (dim : M.d = 2*a)
    {L : (ambient M).X.Line} (amp : L.IsVeryAmple (ambient M).π) :
    ∀ᶠ n : ℕ in atTop, Marked (G := ambient M) (X := M.bar)
      s (oneS M.bar.X) (twoS M.bar.X) a (boundary M) (L^n) := by
  have : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  have := M.projective
  have := IsProjective.isProper M.bar.π
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have : PathConnectedSpace (M.bar.pt (Sp.pt s)) := by
    refine pathConnectedSpace_pt_of_snc M.snc M.j ?_ (Sp.pt s)
    exact fun x h => (M.range x).mpr h
  obtain ⟨T,hT,haff⟩ := downstairs M.snc a
  let p := ProjectiveLine.π M.bar.X
  have hs := line_snc M.bar.X (M.bar.π ≫ Sp.map (algebraMap ℚ K))
  let e := Equiv.sumAssoc M.Label (Fin 2) Unit
  have ident (i) : withMarkers M i =
      Sum.elim (fun i => (M.D i).comap p)
        (Sum.elim (centerIdeal M.bar.X) (fun _ : Unit => doubleIdeal M.bar.X)) (e i) := by
    rcases i with (i|i)|i <;> rfl
  have h := upstairs (G := ambient M) (R := boundary M) (U := doubleIdeal M.bar.X)
    (p := p) rfl hs e.injective ident hT
  obtain ⟨c,ho,eq⟩ := union_open (sep M.bar.X)
  have ac : IsClosedImmersion (oneS M.bar.X) := by
    have : IsClosedImmersion (oneS M.bar.X ≫ p) := by rw [show oneS M.bar.X ≫ p = 𝟙 _ from mk_π ..]; infer_instance
    exact IsClosedImmersion.of_comp _ p
  refine @select_power K _ (ambient M) M.bar _ (boundary M) a (doubleIdeal M.bar.X) _ _ _ _ s _ ha (fun x => (M.rdim_eq x).trans dim)
    (fun x => by rw [dimension,dim]) h (oneS _) (twoS _) c ho eq ?_ inferInstance ?_ ?_ ?_ _ amp
  · change oneS M.bar.X ≫ p ≫ M.bar.π = _
    rw [← Category.assoc,show oneS M.bar.X ≫ p = 𝟙 _ from mk_π ..,Category.id_comp]
  · rw [doubleIdeal,mul_comm]
    exact ker_union_le
  · intro i
    rw [← comap_comp,← comap_comp,show oneS M.bar.X ≫ p = 𝟙 _ from mk_π ..,
      show twoS M.bar.X ≫ p = 𝟙 _ from mk_π ..]
  · intro i
    rw [← comap_comp,show oneS M.bar.X ≫ p = 𝟙 _ from mk_π ..,Scheme.IdealSheafData.comap_id]
    exact haff i

#print axioms cylinder
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
