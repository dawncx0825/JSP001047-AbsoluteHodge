module
public import Bridge.OpenNormalize
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-! Write a primitive in the first k diagram degrees as a system of
smooth forms with alternating boundary equations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti ZArrow
set_option maxHeartbeats 1500000
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H
set_option quotPrecheck false
variable {ι : Type} [LinearOrder ι] [Fintype ι]

section
variable {S : Scheme.{0}} (X : Cube ι ⥤ SFT S) (s : S.pt ℂ)
abbrev FaceForms := ∀ a : Cube ι, Form ((X.obj a).pt s)

def eraseMap (a : Cube ι) (i : ι) : X.obj a ⟶ X.obj (Cube.erase a i) :=
  X.map (Cube.face (Cube.erase_subset a i))

def onErase (a : Cube ι) (i : ι) :=
  Form.pullGlobal ((eraseMap X a i).an s) (smoothAtAn s _)

def faces (γ : FaceForms X s) (a : Cube ι) : Form ((X.obj a).pt s) :=
  ∑ i ∈ a.unop, Cube.sign a i • onErase X s a i (γ (Cube.erase a i))

structure Equations (n : ℤ) (k : ℕ) (α : Form ((X.obj Cube.empty).pt s))
    (γ : FaceForms X s) : Prop where
  deg : ∀ a, (γ a).HasDeg (n - (a.unop.card:ℤ) - 1)
  origin : Form.d (γ Cube.empty) = α
  rel : ∀ a, a.unop.Nonempty → a.unop.card < k →
    faces X s γ a + Cx.sign a.unop.card • Form.d (γ a) = 0
end

variable {K : Type} [Field K] {s : K →+* ℂ} {n : ℤ} {X : Cube ι ⥤ SchFT K}
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)
local notation "Q" => formsVia AF
local notation "A" => Cube.cell X

def readFace (y : T X (Q) (n-1)) : FaceForms X (Sp.pt s) :=
  fun a => Form.val (y.val a (n - (a.unop.card:ℤ) - 1))

theorem read_horizontal (y : T X (Q) (n-1)) (a : Cube ι) :
    Form.val (∑ b : Cube ι, (act (Q) (mapZ X (Cube.d a b))).f
      (n - (a.unop.card:ℤ)) (y.val b (n - (a.unop.card:ℤ)))) =
      faces X (Sp.pt s) (readFace (n := n) y) a := by
  let J := a.unop.image (Cube.erase a)
  have sub : J ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset sub, Finset.sum_image, map_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Cube.d_eq _ _ (Cube.face (Cube.erase_subset a i)),Cube.δ_erase hi,
      mapZ_zsmul,mapZ_of,map_zsmul,act_of]
    let b := Cube.erase a i
    have e : n - (a.unop.card:ℤ) = n - (b.unop.card:ℤ) - 1 := by
      have g : b.unop.card + 1 = a.unop.card := Finset.card_erase_add_one hi
      omega
    rw [e]
    change Form.val (Cube.sign a i • ((Q).map (eraseMap X a i).op).f _ (y.val b _)) = _
    rw [map_zsmul]
    rfl
  · exact fun _ hi _ hj e => a.unop.erase_injOn hi hj (congrArg unop e)
  · intro b _ hb
    have e : Cube.δ a b = 0 := by
      by_contra h
      obtain ⟨i,hi,rfl⟩ := Cube.δ_support h
      exact hb (Finset.mem_image_of_mem _ hi)
    simp [Cube.d_zero e]

theorem equations_of_low {k : ℕ} (hk : 0 < k)
    {α : Form ((X.obj Cube.empty).pt (Sp.pt s))} (da : α.HasDeg n)
    {x : T X (Q) n} (ax : Ambient x) (ox : x.val Cube.empty n = Form.term n α)
    (y : T X (Q) (n-1))
    (low : ∀ i, (A).deg i < k → ∀ q,
      (((A).coh (Q)).d (sub_add_cancel n 1) y).val i q = x.val i q) :
    Equations X (Sp.pt s) n k α (readFace (n := n) y) := by
  refine ⟨fun _ => Form.hasDeg_val _,?_,?_⟩
  · have e := low Cube.empty (by simp [Cube.empty,hk]) n
    rw [at_origin,ox] at e
    have u := congrArg (Form.val (X := (X.obj Cube.empty).pt (Sp.pt s)) (U := ⊤) (i := n)) e
    erw [da.val_term] at u
    unfold readFace
    rw [show n - ((Cube.empty : Cube ι).unop.card:ℤ) - 1 = n-1 by simp [Cube.empty]]
    exact u
  · intro a ha hel
    let q := n - (a.unop.card:ℤ)
    have e := low a (by rw [Cube.cell_deg]; exact_mod_cast hel) q
    rw [ax a ha q,Cell.val_d] at e
    have u := congrArg (Form.val (X := (X.obj a).pt (Sp.pt s)) (U := ⊤) (i := q)) e
    erw [map_add,map_zsmul,map_zero] at u
    rw [← read_horizontal]
    exact u

#print axioms equations_of_low
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
