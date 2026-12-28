module
public import Bridge.DescendNF
public import Bridge.Column
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom

/-! A Hodge condition known only after extension to the algebraic closure
still gives finite twisted columns for the full number-field action. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ
open OAI.NumberTheory.Transcendence Groups MumfordTate.Spec Arith.Local
open AbsoluteHodge.Polar
variable {K : Type} [Field K] {Y : SchFT K} (hs : Smooth Y.π) (hp : IsProjective Y.π)
local notation "C" => Cell.single Y
local notation "D" => asQP Y hs hp

section
variable {L : Type} [Field L] {Z : SchFT L} {u : K →+* L}
  {f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map u)} (hf : f.IsCart) (j : ℕ)
local notation "m" => (2*(j:ℤ))

include hf in
theorem hodge_on_cart {s : K →+* ℂ} {t : L →+* ℂ} (e : t.comp u = s)
    (v : (C).HB (Sp.pt s) ℚ m)
    (hv : (Cell.single Z).castB (Sp.pt t) m ℚ ℂ (f.pullB ℚ m (Geo.hol_pt_comp e) v)
      ∈ (Cell.single Z).F t m j)
    {W : SchFT L} (a : Cell.Along (Cell.single W) (C) (Sp.map u)) :
    (Cell.single W).castB (Sp.pt t) m ℚ ℂ (a.pullB ℚ m (Geo.hol_pt_comp e) v) ∈
      (Cell.single W).F t m j := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  rw [← Cell.coeffB_algebraMap, Cell.Along.coeffB_pullB, Cell.coeffB_algebraMap] at hv
  rw [← Cell.coeffB_algebraMap, Cell.Along.coeffB_pullB, Cell.coeffB_algebraMap]
  rw [← hf.lcomp_vertLift a, Cell.Along.pullB_lcomp]
  exact Cell.pullB_mem_F (hf.vertLift a) hv

variable (g : Z.X ⟶ Y.X) (hg : g ≫ Y.π = Z.π ≫ Sp.map u)
    (hs' : Smooth Z.π) (hp' : IsProjective Z.π)
    (hc : (Cell.Along.single (Sp.map u) g hg).IsCart) (b : L →+* Qbar)

include hc hs' hp' in
theorem plate_filtered_from_cart
    (v : (C).HB (Sp.pt (arch (b.comp u))) ℚ m)
    (hv : (Cell.single Z).castB (Sp.pt (arch b)) m ℚ ℂ
      ((Cell.Along.single (Sp.map u) g hg).pullB ℚ m
        (Geo.hol_pt_comp (show (arch b).comp u = arch (b.comp u) from rfl)) v)
      ∈ (Cell.single Z).F (arch b) m j) :
    emb ℂ ((cellBetti Y hs hp (arch (b.comp u)) ℚ m).symm v) ∈
      ((D).realizeN (b.comp u) m).F j := by
  let φ := asQPAlong u g hg hs hp hs' hp'
  let q := (Sing.bPull (φ.pt (arch b)).hom.continuous ℚ).sliceQ m
  let ht := Geo.hol_pt_comp (show (arch b).comp u = arch (b.comp u) from rfl)
  have nat (x) : cellBetti Z hs' hp' (arch b) ℚ m (q x) =
      (Cell.Along.single (Sp.map u) g hg).pullB ℚ m ht
        (cellBetti Y hs hp (arch (b.comp u)) ℚ m x) :=
    cellBetti_along u g hg hs hp hs' hp' (arch b) ht ℚ m x
  have inj : Function.Injective q := by
    intro x y h
    apply (cellBetti Y hs hp (arch (b.comp u)) ℚ m).injective
    apply (hc.bijective_pullB ℚ m ht).injective
    rw [← nat, ← nat, h]
  have hb := (D).hom_bc_seatN u b m
  have hm := (φ.hom_seat_slice b m).comp hb
  have hi : Function.Injective (q ∘ₗ LinearMap.id) := inj
  apply (hm.mem_F hi _ _).mp
  rw [baseChange_emb]
  have h := filtered_hodge Z hs' hp' b j (projective_filtered_periods Z hs' hp' b j) _ hv
  have he := nat ((cellBetti Y hs hp (arch (b.comp u)) ℚ m).symm v)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [← he, LinearEquiv.symm_apply_apply] at h
  exact h

end

section
variable {n : Type} [Fintype n] [DecidableEq n] (j : ℕ)
local notation "m" => (2*(j:ℤ))

/-- The arithmetic action here is that of K, including all automorphisms of
its algebraic closure over K. -/
theorem columns_of_plate (b : K →+* Qbar)
    (v : (C).HB (Sp.pt (arch b)) ℚ m)
    (hv : emb ℂ ((cellBetti Y hs hp (arch b) ℚ m).symm v) ∈ ((D).realizeN b m).F j)
    (R : (C).Frames (arch b) m n) : (Set.range (etColumn R two j v)).Finite := by
  let : Algebra K Qbar := b.toAlgebra
  have : CharZero K := b.charZero
  let : IsScalarTower ℚ K Qbar := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ Qbar)
      (b.comp (algebraMap ℚ K))) x
  let : IsAlgClosure K Qbar := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  apply columns_of_geometric Y j (arch b) rfl R v
  let c := Y.cart (Sp.map b)
  have h₁ := MorphismProperty.of_isPullback (P := @Smooth) c.pb hs
  have h₂ := MorphismProperty.of_isPullback (P := @IsProjective) c.pb hp
  let ht : (Sp.map b).pt (Sp.pt qbarComplex.toRingHom) = Sp.pt (arch b) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
  let x := (cellBetti Y hs hp (arch b) ℚ m).symm v
  have hf := scheme_orbit Y hs hp b j x hv
  unfold geometricOrbitFinite at hf
  let φ := asQPAlong b c.hom c.over hs hp h₁ h₂
  apply (hf.image (fiberMap (D) b (Y.baseChange (Sp.map b)) h₁ h₂ φ
    qbarComplex.toRingHom m 2)).subset
  rintro _ ⟨τ,rfl⟩
  refine ⟨_,⟨⟨absolute τ,absolute_fixes τ⟩,rfl⟩,?_⟩
  have he := fiber_orbit_square c.hom c.over hs hp h₁ h₂
    (Cell.Along.isCart_singleCart c) j ht τ x
  unfold x at he
  erw [LinearEquiv.apply_symm_apply] at he
  exact he

variable {Z : SchFT qbar} {u : K →+* qbar}
    {f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map u)} (hf : f.IsCart)
include hs hp hf

private theorem descended_columns_aux (b : qbar →+* Qbar)
    (v : (C).HB (Sp.pt (arch (b.comp u))) ℚ m)
    (hv : (Cell.single Z).castB (Sp.pt (arch b)) m ℚ ℂ
      (f.pullB ℚ m (Geo.hol_pt_comp (show (arch b).comp u = arch (b.comp u) from rfl)) v)
      ∈ (Cell.single Z).F (arch b) m j)
    (R : (C).Frames (arch (b.comp u)) m n) : (Set.range (etColumn R two j v)).Finite := by
  let c := Y.cart (Sp.map u)
  have h₁ := MorphismProperty.of_isPullback (P := @Smooth) c.pb hs
  have h₂ := MorphismProperty.of_isPullback (P := @IsProjective) c.pb hp
  have h := hodge_on_cart hf j (show (arch b).comp u = arch (b.comp u) from rfl)
    v hv (Cell.Along.singleCart c)
  exact columns_of_plate hs hp j (b.comp u) v
    (plate_filtered_from_cart hs hp j c.hom c.over h₁ h₂
      (Cell.Along.isCart_singleCart c) b v h) R

private theorem descended_columns_cast (b : qbar →+* Qbar) (s : qbar →+* ℂ)
    (t : K →+* ℂ) (hb : arch b = s) (e : s.comp u = t)
    (v : (C).HB (Sp.pt t) ℚ m)
    (hv : (Cell.single Z).castB (Sp.pt s) m ℚ ℂ
      (f.pullB ℚ m (Geo.hol_pt_comp e) v) ∈ (Cell.single Z).F s m j)
    (R : (C).Frames t m n) : (Set.range (etColumn R two j v)).Finite := by
  subst t s
  exact descended_columns_aux hs hp j hf b v hv R

end

include hs hp in
theorem descended_columns {Z : SchFT qbar} {u : K →+* qbar}
    {f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map u)} (hf : f.IsCart)
    (j : ℕ) [Algebra ℚ K] (t : K →ₐ[ℚ] ℂ) (i : qbar →ₐ[ℚ] ℂ)
    (e : i.toRingHom.comp u = t.toRingHom)
    (v : Betti (C) (2*(j:ℤ)) t)
    (hv : Hodge Z j i (f.pullB ℚ (2*(j:ℤ)) (Geo.hol_pt_comp e) v))
    {n : Type} [Fintype n] [DecidableEq n] (b : (C).Frames t.toRingHom (2*(j:ℤ)) n) :
    (Set.range (etColumn b two j v)).Finite :=
  descended_columns_cast hs hp j hf (point i).toRingHom i.toRingHom t.toRingHom
    (arch_point i) e v hv b

end AbsoluteHodge.Bridge
