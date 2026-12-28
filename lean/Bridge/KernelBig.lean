module
public import Bridge.KernelRead
/-! The geometric specialization theorem for the moving polynomial
pencil over any field embedded in the complex numbers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Metric Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
open Scheme.IdealSheafData LineBundle
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K}
    [Smooth Y.π] [IsProjective Y.π] [AnalyticMoves] {d n : ℕ}
    {b g h : Y.X.Raw} {u : (family Y).X.Raw} {ι : Type} [Finite ι]
    {D : ι → Y.X.IdealSheafData} {I : (family Y).X.IdealSheafData}
    {G H : Y.X.IdealSheafData}

theorem reads (wl : WeakLefschetz.Compact)
    (dim : ∀ z, Y.π.rdim z = d+1) (hn : 2 ≤ n) (pow : ∃ a : Y.X.Raw, b = a ^ n)
    (units : ∀ z, IsUnit (b z) ↔ ∀ i, z ∉ (D i).support)
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    {L : Y.X.Line} (hl : L.IsVeryAmple Y.π)
    (hb : L.Reg b) (hg : L.Reg g) (hh : L.Reg h)
    (hu : ((projY Y).lineMap L).Reg u)
    (stg : ∀ x, G.stalk x = Ideal.span {g x})
    (sng : Y.π.SNC (fun k => Option.elim k G D))
    (sth : ∀ x, H.stalk x = Ideal.span {h x})
    (snh : Y.π.SNC (fun k => Option.elim k H D)) : Reads s Y I d := by
  have := IsProjective.isProper Y.π
  have := LocallyOfFiniteType.isLocallyNoetherian (family Y).π
  have ha := slope_reg Y b g h u hb hg hh hu
  obtain ⟨J,l⟩ := exists_ideal_line ha
  obtain ⟨r,hr,ok⟩ := slope_good Y b g h u stg sng l
  obtain ⟨p,hp,smooth⟩ := good_parameter Y b g h u sth snh e
  obtain ⟨W,a,pr,op⟩ := compactify I
  obtain ⟨q,hq,van⟩ := global s wl hn pow dim e hl ha hp smooth a
  intro V hv
  have ev : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ V ∧ z ≠ 1 ∧ r.eval₂ s z ≠ 0 ∧
      q.eval₂ s z ≠ 0 ∧ (z ≠ 0 → p.eval₂ s z ≠ 0) :=
    (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ V from hv).and ((eventually_ne_nhds zero_ne_one).and
      ((uncut s hr).and ((uncut s hq).and (punctured s hp))))
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp ev
  have ne : 1 ∉ ball (0:ℂ) δ := fun h => (sub h).2.1 rfl
  have hd := detect s a wl dim e l hl ha units ok smooth van pos
    (fun _ hz => (sub hz).2.2.1) (fun _ hz => (sub hz).2.2.2.1)
    (fun _ hz => (sub hz).2.2.2.2) ne
  exact from_detection s a hd ne (fun _ hz => (sub hz).1)

#print axioms reads
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
