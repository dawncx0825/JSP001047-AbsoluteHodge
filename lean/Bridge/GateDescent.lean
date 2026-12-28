module
public import Bridge.GateCoefficients

/-! The member and both sets of equations are defined over the
base ring. Both SNC conditions hold on the indicated field fiber. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle
variable {R 𝕜 : Type} [CommRing R] [Infinite R] [Field 𝕜] (φ : R →+* 𝕜) (inj : Function.Injective φ)
variable {X Y : Scheme.{0}} {u : Y ⟶ X} {f : X ⟶ Sp R}
    {p : Y ⟶ Sp 𝕜} (sq : IsPullback u p f (Sp.map φ))
    {κ ι : Type} [Fintype ι] [QuasiCompact p]

include inj sq in
theorem paired_over {D : κ → X.IdealSheafData} {T : ι → X.IdealSheafData}
    {t : ι → X.Raw} {M : ι → X.Line} {B : X.Line}
    (h : p.SNC (Sum.elim (fun i => (D i).comap u) (fun i => (T i).comap u)))
    (hd : ∀ y, p.rdim y < 2 * Fintype.card ι)
    (et : ∀ i x, (T i).stalk x = Ideal.span {t i x})
    (rt : ∀ i, (M i).Reg (t i))
    (am : ∀ i, (B * (M i)⁻¹).IsVeryAmple f) :
    ∃ (w : ι → X.Raw) (W : ι → X.IdealSheafData) (I : X.IdealSheafData),
      (∀ i, (B * (M i)⁻¹).Reg (w i)) ∧ (∀ i x, (W i).stalk x = Ideal.span {w i x}) ∧
      B.Reg (∑ i, t i * w i) ∧ (∀ x, I.stalk x = Ideal.span {(∑ i, t i * w i) x}) ∧
      p.SNC (Sum.elim (Sum.elim (fun i => (D i).comap u) (fun i => (T i).comap u))
        (fun i => (W i).comap u)) ∧
      p.SNC (Option.elim · (I.comap u) (fun i => (D i).comap u)) := by
  let L := fun i => B * (M i)⁻¹
  choose η fin s hs hj using fun i => jet_family φ (L i) (am i) sq
  let := fin
  have e (i) : M i * L i = B := by unfold L;rw [mul_left_comm,mul_inv_cancel,mul_one]
  obtain ⟨c,A,J,a,sn,_,b,sg⟩ := subring_pair φ inj
    (L := fun i => u.lineMap (L i)) (M := fun i => u.lineMap (M i)) (B := u.lineMap B)
    (fun i j => u.rawMap (s i j)) h hd (fun i => stalk_section u (et i))
    (fun i => (rt i).pull u) (fun i => by rw [← map_mul,e])
    (fun i j => (hs i j).pull u) hj
  let w (i) := ∑ j, f.spCoord (c ⟨i,j⟩) * s i j
  have rw' (i) : (L i).Reg (w i) := f.reg_sum_spCoord (hs i) _
  have rb : B.Reg (∑ i, t i * w i) := by
    refine reg_sum fun i _ => ?_
    rw [← e i]
    exact (rt i).mul (rw' i)
  choose W hw using fun i => exists_ideal_line (rw' i)
  obtain ⟨I,hi⟩ := exists_ideal_line rb
  refine ⟨w,W,I,rw',hw,rb,hi,?_⟩
  have pull (i) : u.rawMap (w i) = row p (fun i j => u.rawMap (s i j)) (φ ∘ c) i :=
    coeff_pull sq (s i) (fun j => c ⟨i,j⟩)
  have wa : A = fun i => (W i).comap u := by
    funext i
    apply ext_stalk
    intro y
    rw [a,stalk_section u (hw i),pull]
  have ji : J = I.comap u := by
    apply ext_stalk
    intro y
    rw [b,stalk_section u hi,map_sum]
    simp only [map_mul,pull]
  rw [← wa,← ji]
  exact ⟨sn,sg⟩

#print axioms paired_over
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
