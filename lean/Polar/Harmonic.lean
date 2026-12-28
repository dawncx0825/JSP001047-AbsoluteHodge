module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Polarize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Scale

public noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open VK
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] {C : Scene X} (g : Kahler C)
    {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)

section Degree

include hd

theorem level_of_degree {k : ℤ} {a : C.dR} (ha : C.dR.Deg k a) :
    g.level a = ((k : ℂ) - (d : ℂ)) • a := by
  apply C.dR_ext
  funext x
  rw [g.level_deg ha, ← hd x, Int.cast_natCast]
  rfl

/-- The harmonic projector commutes with the grading element in constant
complex dimension. This argument uses gradedness, without any support condition. -/
theorem projector_level (s : g.Package) (a : C.dR) :
    s.p (g.level a) = g.level (s.p a) := by
  induction a using C.tint.induction with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | deg k a ha =>
    have h := C.tint_deg.mp ha
    rw [level_of_degree g hd h, map_smul, level_of_degree g hd (s.dR.graded h)]

theorem projector_lam (s : g.Package) (a : C.dR) :
    s.p (g.lam a) = g.lam (s.p a) := by
  have hl : g.L * s.p = s.p * g.L := LinearMap.ext fun x => (s.p_L x).symm
  have hh : g.level * s.p = s.p * g.level :=
    LinearMap.ext fun x => (projector_level g hd s x).symm
  exact DFunLike.congr_fun (g.triple.centralizes s.p hl hh).symm a

/-- The Weyl element of the Lefschetz triple preserves the harmonic projection. -/
theorem projector_W (s : g.Package) (a : C.dR) :
    s.p (g.W a) = g.W (s.p a) :=
  natural_weyl g.triple.nil_e g.triple.nil_f g.triple.nil_e g.triple.nil_f
    s.p s.p_L (projector_lam g hd s) a

theorem degree_W {k : ℤ} {a : C.dR} (ha : C.dR.Deg k a) :
    C.dR.Deg (2*d-k) (g.W a) := by
  refine C.dR_deg_iff.mpr fun x => ?_
  rw [g.W_apply]
  have h := (g.herm x).deg_W (C.dR_deg_iff.mp ha x)
  refine h.congr ?_
  change (C.dim x : ℤ) - k = _
  rw [← C.two_cdim, ← hd x]
  push_cast
  rfl

theorem type_W {p q : ℤ} {a : C.dR} (ha : C.Both p q a.val) :
    C.Both (d-q) (d-p) (g.W a).val := by
  refine C.both_iff_forall.mpr fun x => ?_
  rw [g.W_apply, ← hd x]
  exact (g.herm x).both_W (C.both_iff_forall.mp ha x)

variable [CompactSpace X]

theorem harmonic_W {a : C.dR} (ha : g.Harmonic a) : g.Harmonic (g.W a) :=
  (g.pkg.harmonic _).mpr ((projector_W g hd g.pkg a).trans
    (congrArg g.W ((g.pkg.harmonic _).mp ha)))

theorem harmonic_W_rep (u : C.dR.H) : g.Harmonic (g.W (g.rep u)) :=
  harmonic_W g hd (g.harmonic_rep u)

theorem middle_W_rep {u : C.dR.H} (hu : C.dR.H.Deg d u) : C.dR.Deg d (g.W (g.rep u)) :=
  (degree_W g hd (g.deg_rep_iff.mpr hu)).cast (by omega)

end Degree

variable [CompactSpace X]

/-- The Weyl operator on smooth de Rham cohomology via harmonic representatives. -/
@[expose] def harmonicWeyl : C.dR.H →ₗ[ℂ] C.dR.H where
  toFun u := C.dR.cl _ (harmonic_W_rep g hd u).cycle
  map_add' u v := by
    apply g.rep_injective
    rw [g.rep_unique (harmonic_W_rep g hd (u+v)), map_add, map_add, map_add,
      g.rep_unique (harmonic_W_rep g hd _), g.rep_unique (harmonic_W_rep g hd _)]
  map_smul' z u := by
    apply g.rep_injective
    rw [g.rep_unique (harmonic_W_rep g hd (z • u)), g.rep_linear, map_smul,
      g.rep_linear, g.rep_unique (harmonic_W_rep g hd _)]
    rfl

theorem rep_harmonicWeyl (u : C.dR.H) :
    g.rep (harmonicWeyl g hd u) = g.W (g.rep u) :=
  g.rep_unique (harmonic_W_rep g hd u)

theorem degree_harmonicWeyl {k : ℤ} {u : C.dR.H} (hu : C.dR.H.Deg k u) :
    C.dR.H.Deg (2*d-k) (harmonicWeyl g hd u) := by
  rw [← g.deg_rep_iff, rep_harmonicWeyl]
  exact degree_W g hd (g.deg_rep_iff.mpr hu)


private theorem revSign_double (p : ℤ) : revSign (p+p) = (-1 : ℂ) ^ p := by
  have h : ((p+p) * (p+p-1)) / 2 = 2 * (p*p-p) + p := by
    rw [show (p+p)*(p+p-1) = (2 * (p*p-p) + p) * 2 by ring]
    omega
  rw [revSign, h, zpow_add₀ (by simp : (-1:ℂ) ≠ 0), zpow_mul]
  simp

omit [CompactSpace X] in
/-- The Weyl operator supplies the sign correction without imposing primitivity. -/
theorem ip_W_diagonal {p : ℤ} {a : C.dR} (ha : C.Both p p a.val) :
    g.ip a.val a.val =
      (-1:ℂ)^p * C.integral (a * g.W (C.dRBar a)).val := by
  have h : C.dR.Deg (p+p) a := C.dR_deg.mpr ha.degree
  rw [ip_through, C.tau_both (C.dR_both_iff.mpr ha), sub_self, zpow_zero, one_smul,
    C.rev_deg h, revSign_double, smul_mul_assoc, C.dR_smul_val, map_smul, smul_eq_mul]

theorem Weyl_L2 {p : ℤ} {u : C.dR.H} (hu : C.dR.H.Deg (p+p) u)
    (hl : u ∈ (C.dRF p).hIm) (hr : C.dRBar.H u ∈ (C.dRF p).hIm) :
    (-1:ℂ)^p * C.integral (g.rep u * g.rep (harmonicWeyl g hd (C.dRBar.H u))).val =
      ((g.L2 (g.rep u).val ^ 2 : ℝ) : ℂ) := by
  rw [rep_harmonicWeyl, g.rep_bar, ← ip_W_diagonal g (g.rep_both hu hl hr),
    g.ip_self (g.test_rep u)]

theorem Weyl_pos {p : ℤ} {u : C.dR.H} (hu : C.dR.H.Deg (p+p) u)
    (hl : u ∈ (C.dRF p).hIm) (hr : C.dRBar.H u ∈ (C.dRF p).hIm) (hn : u ≠ 0) :
    0 < (-1:ℂ)^p * C.integral (g.rep u * g.rep (harmonicWeyl g hd (C.dRBar.H u))).val := by
  rw [Weyl_L2 g hd hu hl hr]
  have h : (g.rep u).val ≠ 0 := by
    intro e
    apply hn
    apply g.rep_injective
    rw [map_zero]
    exact C.dR_ext e
  exact_mod_cast sq_pos_of_pos (g.L2_pos (g.test_rep _) h)

/-- Positivity against the trace of cup product on de Rham cohomology. -/
theorem Weyl_trace_pos (t : C.dR.H → ℂ)
    (ht : ∀ a h, t (C.dR.cl a h) = C.integral a.val)
    {p : ℤ} {u : C.dR.H} (hu : C.dR.H.Deg (p+p) u)
    (hl : u ∈ (C.dRF p).hIm) (hr : C.dRBar.H u ∈ (C.dRF p).hIm) (hn : u ≠ 0) :
    0 < (-1:ℂ)^p * t (C.dRCup.H u (harmonicWeyl g hd (C.dRBar.H u))) := by
  have E (x y : C.dR.H) :
      t (C.dRCup.H x y) = C.integral (g.rep x * g.rep y).val := by
    have hxy : C.dRCup.H x y = C.dRCup.H (C.dR.cl _ (g.cycle_rep x))
        (C.dR.cl _ (g.cycle_rep y)) := by rw [g.cl_rep, g.cl_rep]
    rw [hxy, C.dRCup.H_cl, ht]
    rfl
  rw [E]
  exact Weyl_pos g hd hu hl hr hn

end AbsoluteHodge.Polar
