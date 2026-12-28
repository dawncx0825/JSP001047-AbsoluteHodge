module
public import Bridge.KernelDescend
/-! The geometric specialization theorem for the moving polynomial
pencil over an arbitrary coefficient ring with a complex point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Metric Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
open Scheme.IdealSheafData LineBundle
set_option maxHeartbeats 1600000
variable {K : Type} [CommRing K] (s : K →+* ℂ) {Y : SchFT K}
    [Smooth Y.π] [IsProjective Y.π] [AnalyticMoves] {d n : ℕ}
    {b g h : Y.X.Raw} {u : (family Y).X.Raw} {ι : Type} [Finite ι]
    {D : ι → Y.X.IdealSheafData} {I : (family Y).X.IdealSheafData}
    {G H : Y.X.IdealSheafData}

theorem relative (wl : WeakLefschetz.Compact)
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

  obtain ⟨f,p,ef,et⟩ := lifted s Y
  apply descend s Y I _ p
  let Z := Y.baseChange (Sp.map s)
  let k := (Y.cart (Sp.map s)).hom
  have sq := (Y.cart (Sp.map s)).pb
  have : Smooth Z.π := MorphismProperty.of_isPullback sq inferInstance
  have : IsProjective Z.π := IsProjective.of_isPullback sq inferInstance
  have st : ∀ x, (I.comap f).stalk x =
      Ideal.span {equation Z (k.rawMap b) (k.rawMap g) (k.rawMap h) (f.rawMap u) x} := by
    intro x
    rw [stalk_section f e,changed_eqn s Y ef et]
  have hu' : ((projY Z).lineMap (k.lineMap L)).Reg (f.rawMap u) := by
    have a := hu.pull f
    rw [← MonoidHom.comp_apply,← comp_lineMap,ef,comp_lineMap] at a
    exact a
  let D' := fun i => (D i).comap k
  have ch (J : Y.X.IdealSheafData) (t : Y.π.SNC (fun i => Option.elim i J D)) :
      Z.π.SNC (fun i => Option.elim i (J.comap k) D') := by
    have e : (fun i => Option.elim i (J.comap k) D') =
        (fun i => (Option.elim i J D).comap k) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact t.baseChange sq
  refine reads (RingHom.id ℂ) wl (fun x => (rdim_baseChange sq x).trans (dim _))
    hn ?_ ?_ st (hl.baseChange sq) (hb.pull k) (hg.pull k) (hh.pull k) hu'
    (stalk_section k stg) (ch G sng) (stalk_section k sth) (ch H snh)
  · obtain ⟨v,hv⟩ := pow
    exact ⟨k.rawMap v,by rw [hv,map_pow]⟩
  · intro x
    rw [isUnit_rawMap,units]
    apply forall_congr'
    intro i
    rw [show D' i = (D i).comap k from rfl,support_comap]
    rfl

#print axioms relative
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
