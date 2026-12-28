module
public import Bridge.OrbitFrameReading

/-! The lower estimate only needs stability for the actual, untrimmed
pair of flags at the base point. The smaller dormant tape maps into it. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.FlagInterpolation PeriodBounds.LimitStates
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
variable {n : Type} [Fintype n] [DecidableEq n] {G : Filtration n}
    {e : n → ℤ} {A : Pairing n} {N : ℕ}

def base (u : Ultrafilter ℕ) (e : n → ℤ) (G : Filtration n) : Pack u n :=
  Pack.two 0 (fuse u fun _ => active e) (fuse u fun _ => G)

theorem base_valid (u : Ultrafilter ℕ) (e : n → ℤ) (hg : A.Pure G)
    (hn : 1 ≤ N) (ha : A.L ≤ N) : (base u e G).Valid N := by
  have hf : Fits A.L G := ⟨hg.anti,hg.top,hg.bot⟩
  have hd : Fits N (fuse u (fun _ => G)) :=
    fuse_fits (Eventually.of_forall fun _ => hf.mono ha)
  have he : Fits N (fuse u (fun _ => active e)) :=
    fuse_fits (Eventually.of_forall fun _ => (step_fits _).mono hn)
  intro r
  fin_cases r
  · exact he
  · exact hd
  · exact hd

variable [Digit] [Arena.Facts] {S : Scale ℕ} {K : LogScale S.U}
    {H : ℕ → Region} [S.Brief H] {l r : ℝ} {q : ℕ} {k : ℕ → ℝ}
    {B : ℕ → Matrix (Fin q) n ℤ} {π : Proj n q} {L : Lift n q}

theorem Normal.source_base (h : Normal k B G π L) (hg : A.Pure G) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (e : n → ℤ) :
    t.obj H (source S.U e A.L G π L) ≤ t.obj H (base S.U e G) := by
  have hd : fuse S.U (fun _ => trimmed A.L G π L) ≤ fuse S.U (fun _ => G) :=
    fuse_le (Eventually.of_forall fun _ => trimmed_le hg π L h.adapted)
  have har : (source S.U e A.L G π L).Arrow K (base S.U e G)
      (matrixGerm S.U (fun _ => (1 : Matrix n n ℤ))) := by
    rw [matrixGerm_one]
    refine ⟨.sub_one,weight_zero _,?_⟩
    intro i
    rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),maps_one_iff]
    fin_cases i
    · exact le_rfl
    · exact hd
    · exact hd
  apply t.C.arrow_id_iff.mp
  apply (t.aimed H _ (source_valid S.U e hg π L hn ha) (base_valid S.U e hg hn ha) har).congr
  intro j
  rw [transpose_one,← copP_int,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  exact copP_one _

theorem nearby_obj (t : Tint S K N) {X Y : Pack S.U n} (hx : X.Valid N)
    (hy : Y.Valid N) (hw : X.wt = Y.wt) {D : ℝ} (hd : t.c < D)
    (hp : ∀ i, Nearby K t.ξ D i (X.flag i) (Y.flag i)) :
    t.obj H X = t.obj H Y := by
  apply Subtype.ext
  exact congrArg (fun a : ComplexBand t.B Therm.front n => a.onBand H)
    (t.lights.stable hx hy hw hd hp)

variable [NeZero q]
local notation "Z" => ℤ_[Digit.val]

theorem Normal.lower_nearby (h : Normal K.height B G π L) (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h0 : ∀ j, B j 0 = e) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (x : Score S n) (T : ℕ → Matrix (Fin q) n Z)
    (hf : ∀ j, ∃ U : Matrix (Fin q) (Fin q) Z,
      (B j).map (Int.cast : ℤ → Z) = U * (T j * (x.g j)⁻¹.val))
    (hx : x.pack.Valid N) (hw : x.wt = 0) {D : ℝ} (hd : t.c < D)
    (hp : ∀ i, Nearby K t.ξ D i ((base S.U e G).flag i) (x.pack.flag i)) :
    2 * q * r + 2 * t.L.ηs * ((q:ℝ)-1) ≤
      t.C.size (t.C.back (fun j => copP (H j) (T j)ᵀ) (t.reading x H)) := by
  apply h.lower_reading hu hg h0 t hn ha hbox hl hr x T hf
  exact (h.source_base hg t hn ha e).trans_eq
    (nearby_obj t (base_valid S.U e hg hn ha) hx hw.symm hd hp)

end AbsoluteHodge.Bridge.OrbitFrame
