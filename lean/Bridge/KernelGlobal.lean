module
public import Bridge.KernelPatch
public import Bridge.KernelCompact
public import Bridge.OrbitRealTubeDetect
/-! Global compact-support vanishing for the genuine moving equation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt SFT
open OAI.NumberTheory.Transcendence MumfordTate.M Betti WeakLefschetz LineBundle
open Disk.Nearby
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] (s : K →+* ℂ)

theorem compact_support (wl : WeakLefschetz.Compact) {W V : SchFT K}
    (a : V ⟶ W) [IsOpenImmersion a.hom] [IsProper W.π] [Smooth V.π]
    [IsAffine V.X] {r : ℕ} (dm : ∀ x, V.π.rdim x = r+1) :
    Subsingleton (subH ℚ (range (a.an (Sp.pt s)))ᶜ r) := by
  let b := W.closedImm (Scheme.IdealSheafData.vanishingIdeal a.hom.opensRange.compl)
  have pp : PDPair b a (r+1) := ⟨a.truePair_vanishingIdeal,inferInstance,inferInstance,dm⟩
  have := wl s b a _ pp (r:ℤ) (by omega)
  have e : range (b.an (Sp.pt s)) = (range (a.an (Sp.pt s)))ᶜ := by
    rw [a.range_an,b.range_an,pp.range]
    change _ = (W.anSet (Sp.pt s) (range b.hom))ᶜᶜ
    rw [compl_compl]
  exact (subEquiv ℚ _ _ (b.isEmbedding_an _) e _).injective.subsingleton

variable {Y : SchFT K} {b g h : Y.X.Raw} {u : (family Y).X.Raw}
    {I : (family Y).X.IdealSheafData} {ι : Type}
    {D : ι → Y.X.IdealSheafData} {W : SchFT K}

def exterior (I : (family Y).X.IdealSheafData) (a : forget (total I) ⟶ W)
    (l : (family Y).X.Raw) (q : K[X]) : Set (W.pt (Sp.pt s)) :=
  (a.an (Sp.pt s) '' {z : (forget (total I)).pt (Sp.pt s) |
    incl I z.val.support ∈ patch Y l q})ᶜ

theorem global (wl : WeakLefschetz.Compact)
    [Smooth Y.π] [IsProper Y.π] [IsLocallyNoetherian (family Y).X]
    {n d : ℕ} (hn : 2 ≤ n) (hb : ∃ a : Y.X.Raw, b = a ^ n)
    (dim : ∀ z, Y.π.rdim z = d+1)
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    {L : Y.X.Line} (hl : L.IsVeryAmple Y.π)
    (ha : ((projY Y).lineMap L).Reg (slope Y b g h u))
    {p : K[X]} (hp : p.eval 1 ≠ 0)
    (ok : ∀ z, IsUnit (Sp.raw p ((family Y).π z)) → (family Y).π.SNCAt z (combined I D))
    (a : forget (total I) ⟶ W) [IsOpenImmersion a.hom] [IsProper W.π] :
    ∃ q : K[X], q.eval 0 ≠ 0 ∧
      Subsingleton (piece (exterior s I a (slope Y b g h u) q) univ d) := by
  obtain ⟨q,hq,good⟩ := smooth_patch hn hb dim e ha hp ok
  let U := incl I ⁻¹ᵁ patch Y (slope Y b g h u) q
  let T := forget (total I)
  let V := T.openSub U
  let k := T.openImm U
  have eq : V.π = k.hom ≫ (total I).π ≫ line K := k.over.symm
  have prop (x : V.X) : V.π.SmoothAt x ∧ V.π.rdim x = d+1 := by
    have g := good (k.hom x) x.property
    rw [eq]
    exact ⟨(k.hom.smoothAt x).comp g.1,by
      rw [(k.hom.smoothAt x).rdim_comp g.1,rdim_of_etale,zero_add,g.2]⟩
  have : Smooth V.π := smooth_iff_forall_smoothAt.mpr fun x => (prop x).1
  have : IsAffine V.X := (affine_patch hl ha q).preimage (incl I)
  have eq' : exterior s I a (slope Y b g h u) q = (range ((k ≫ a).an (Sp.pt s)))ᶜ := by
    have r : range (k.an (Sp.pt s)) =
        {z : T.pt (Sp.pt s) | incl I z.val.support ∈ patch Y (slope Y b g h u) q} :=
      k.range_an_eq _ (show range k.hom = (U : Set _) from U.range_ι)
    unfold exterior
    rw [← r,← Set.range_comp]
    rfl
  refine ⟨q,hq,Disk.Ambient.Centered.everywhere _ ?_⟩
  rw [eq']
  have : IsOpenImmersion (k ≫ a).hom := by rw [SFT.comp_hom];infer_instance
  exact compact_support s wl (k ≫ a) (fun x => (prop x).2)

#print axioms global
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
