module
public import Bridge.GateCrossRing
public import Bridge.GateChoice
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate.Moving
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [CommRing K]
open ProjectiveLine
theorem level_snc {G X : SchFT K} {μ : Type} {R : μ → G.X.IdealSheafData}
    {U : G.X.IdealSheafData} {d : ℕ} {T : Fin d → G.X.IdealSheafData}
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



variable {M : AffineCompactification K} {a : ℕ} {g : (ambient M).X.Raw}
    (A : Configuration M a g)

theorem cuts :
    M.bar.π.SNC (Sum.elim A.T (fun i => (A.W (some i)).comap (oneS M.bar.X))) := by
  obtain ⟨c,ho,he⟩ := union_open (sep M.bar.X)
  let p := ProjectiveLine.π M.bar.X
  have eq : oneS M.bar.X ≫ p = 𝟙 _ := mk_π ..
  have h := @level_snc K _ (ambient M) M.bar _ (boundary M) (doubleIdeal M.bar.X)
    a (fun i => (A.T i).comap p) A.W A.sn (oneS M.bar.X) c ho he (levelOne M.bar).over
  simpa only [← comap_comp,eq,Scheme.IdealSheafData.comap_id] using h

include A in
theorem meet (s : K →+* ℂ) [PathConnectedSpace (M.bar.pt (Sp.pt s))]
    (pos : 0 < a) (dim : M.d = 2*a) :
    ∃ C : GateCrossing s M.bar a,
      (C.z.hom ≫ oneS M.bar.X).rawMap g = 0 ∧ (C.z.hom ≫ twoS M.bar.X).rawMap g = 0 ∧
      (C.w.hom ≫ oneS M.bar.X).rawMap g = 0 := by
  have := M.projective
  have := IsProjective.isProper M.bar.π
  have := level_closed M.bar
  have : IsClosedImmersion (oneS M.bar.X) := level_closed M.bar
  obtain ⟨C,hz,hw⟩ := crossing s pos (fun x => (M.rdim_eq x).trans dim) (cuts A)
    A.af (fun i => by rw [support_comap];exact (A.aw _).preimage _)
  refine ⟨C,?_,?_,?_⟩
  · apply A.van
    rintro (_|j)
    · exact Or.inl (ker_union_le.trans (Scheme.Hom.le_ker_comp _ _))
    · left
      change ((A.T j).comap (ProjectiveLine.π M.bar.X)) ≤ _
      rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,← comap_comp,oneS,mk_π,Scheme.IdealSheafData.comap_id,hz]
      exact le_iSup A.T j
  · apply A.van
    rintro (_|j)
    · left
      change doubleIdeal M.bar.X ≤ _
      rw [doubleIdeal,mul_comm]
      exact ker_union_le.trans (Scheme.Hom.le_ker_comp _ _)
    · left
      change ((A.T j).comap (ProjectiveLine.π M.bar.X)) ≤ _
      rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,← comap_comp,twoS,mk_π,Scheme.IdealSheafData.comap_id,hz]
      exact le_iSup A.T j
  · apply A.van
    rintro (_|j)
    · exact Or.inl (ker_union_le.trans (Scheme.Hom.le_ker_comp _ _))
    · right
      rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,hw]
      exact le_iSup (fun i => (A.W (some i)).comap (oneS M.bar.X)) j

#print axioms cuts
#print axioms meet
end AbsoluteHodge.Bridge.Affine.Pencil.Gate.Moving
