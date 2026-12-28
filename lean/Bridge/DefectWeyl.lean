module
public import Bridge.CurveInvariantWeyl

/-! Natural Weyl corrections for differing fibers. Extend an intertwiner
to the off-diagonal block of a direct sum before using centralization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Module CategoryTheory
open AbsoluteHodge.Polar
open scoped Common.Analytic

section
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {e f h : End ℂ V} {e' f' h' : End ℂ U}

theorem nil_prod (a : IsNilpotent e) (b : IsNilpotent e') :
    IsNilpotent (e.prodMap e') := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  have p (k : ℕ) (x : V × U) :
      (e.prodMap e' ^ k) x = ((e^k) x.1,(e'^k) x.2) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',pow_succ',End.mul_apply,ih];rfl
  refine ⟨n+m,LinearMap.ext fun x => ?_⟩
  rw [p,pow_eq_zero_of_le (Nat.le_add_right n m) hn,
    pow_eq_zero_of_le (Nat.le_add_left m n) hm]
  rfl

theorem weyl_natural (t : VK.Triple e f h) (u : VK.Triple e' f' h')
    (L : V →ₗ[ℂ] U) (he : ∀ x, L (e x) = e' (L x)) (hh : ∀ x, L (h x) = h' (L x))
    (x : V) : L (VK.weyl e f x) = VK.weyl e' f' (L x) := by
  have p : VK.Triple (e.prodMap e') (f.prodMap f') (h.prodMap h') := by
    refine ⟨?_,?_,?_,nil_prod t.nil_e u.nil_e,nil_prod t.nil_f u.nil_f⟩
    · exact LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun t.ef x.1) (DFunLike.congr_fun u.ef x.2)
    · exact LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun t.he x.1) (DFunLike.congr_fun u.he x.2)
    · exact LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun t.hf x.1) (DFunLike.congr_fun u.hf x.2)
  let a : End ℂ (V × U) := (0 : V × U →ₗ[ℂ] V).prod (L ∘ₗ LinearMap.fst ℂ V U)
  have pe : e.prodMap e' * a = a * e.prodMap e' :=
    LinearMap.ext fun y => Prod.ext (map_zero e) (he y.1).symm
  have ph : h.prodMap h' * a = a * h.prodMap h' :=
    LinearMap.ext fun y => Prod.ext (map_zero h) (hh y.1).symm
  exact VK.natural_weyl t.nil_e t.nil_f u.nil_e u.nil_f L he
    (fun y => congrArg Prod.snd (DFunLike.congr_fun (p.centralizes a pe ph).symm (y,0))) x

end

variable {V U : Type} [TopologicalSpace V] [TopologicalSpace U]
    [CompactSpace V] [CompactSpace U] {C : Scene V} {D : Scene U}
    {d : ℤ} (g : Kahler C) (k : Kahler D)
    (hc : ∀ x, (C.cdim x : ℤ) = d) (hd : ∀ x, (D.cdim x : ℤ) = d)

theorem harmonic_natural (L : C.dR.H →ₗ[ℂ] D.dR.H)
    (hL : C.dR.H.Graded D.dR.H L)
    (h : ∀ u, L (g.LHom.H u) = k.LHom.H (L u))
    (u : C.dR.H) :
    L (harmonicWeyl g hc u) = harmonicWeyl k hd (L u) := by
  let a := k.rep_linear.map ∘ₗ L ∘ₗ harmonicClass g
  have rep (x : C.dR.H) : a (g.rep x) = k.rep (L x) := by
    change k.rep (L (harmonicClass g (g.rep x))) = _
    rw [harmonicClass_rep]
  have he (x) : a (g.L x) = k.L (a x) := by
    change k.rep (L (harmonicClass g (g.L x))) = k.L (k.rep (L (harmonicClass g x)))
    rw [harmonicClass_L,h,k.rep_L]
  have hh (x) : a (g.level x) = k.level (a x) := by
    induction x using C.tint.induction with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | deg i x hx =>
      have hdx := C.tint_deg.mp hx
      have hdy : D.dR.Deg i (a x) := by
        apply k.deg_rep_iff.mpr
        apply hL
        rw [← g.deg_rep_iff,rep_harmonicClass]
        exact g.pkg.dR.graded hdx
      rw [level_of_degree g hc hdx,map_smul,level_of_degree k hd hdy]
  apply k.rep_injective
  rw [← rep,rep_harmonicWeyl,rep_harmonicWeyl,← rep]
  exact weyl_natural g.triple k.triple a he hh _

end AbsoluteHodge.Bridge.Disk
