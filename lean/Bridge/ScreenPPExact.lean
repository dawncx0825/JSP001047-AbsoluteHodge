module
public import Bridge.ScreenPPTiny
public import Bridge.ScreenPPDenom

/-! Apply a weighted integral splitting at each extreme constant flag.
The scalar error cancels in the limit, proving strictness for every
admissible injection and surjection on a wide band. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation FullBand DigitWindows

variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Digit] {B : Batch Ω} {t : Therm} {K : LogScale B.U} {N M : ℕ} {ξ : Splits} {C : ℝ}
    {H : Ω → Region}

omit [DecidableEq I] [DecidableEq J] in
lemma dual_mul (H : Ω → Region) (f : Ω → Matrix J I ℤ) (g : Ω → Matrix I J ℤ)
    (i : Ω) (x : Labels ((H i).all (I × Bool))) :
    dual H f i (dual H g i x) = dual H (fun i => g i * f i) i x := by
  change (I × Bool → Word (H i)) at x
  change (dbl (f i)ᵀ).map (Int.castRingHom _) *ᵥ ((dbl (g i)ᵀ).map (Int.castRingHom _) *ᵥ x) =
    (dbl (g i * f i)ᵀ).map (Int.castRingHom _) *ᵥ x
  rw [transpose_mul, dbl_mul, Matrix.map_mul, mulVec_mulVec]

omit [Digit] [Fintype I] in
lemma scalar_germ (u : Ultrafilter Ω) (d : Ω → ℤ) :
    matrixGerm u (fun i => d i • (1 : Matrix I I ℤ)) = seqGerm u d • 1 := by
  rw [matrixGerm_smul,matrixGerm_one]

variable [FullBand.Numeric] {L : Lamp B t}

lemma scalar_map (a : Lamp.Aimed K N L) {X : Pack B.U I} (hx : X.Valid N)
    (H : Ω → Region) {d : Ω → ℤ} (hd : K.log.Sub (seqGerm B.U d)) :
    Obj.Map (dual H (fun i => d i • (1 : Matrix I I ℤ))) (L.obj H X) (L.obj H X) := by
  apply a.map H _ hx hx
  rw [scalar_germ]
  constructor
  · intro i j
    exact hd.mul ((LogScale.All.sub_one (r := K.log) (A := ℤ)) i j)
  · rw [weighted_iff]
    intro i j h
    have : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    simp only [Matrix.smul_apply,one_apply]
    split
    · contradiction
    · exact smul_zero _
  · intro r
    have eq : ((seqGerm B.U d • (1 : Matrix I I (UltraGerm B.U ℤ)))).map (glow B.U) =
        (glow B.U (seqGerm B.U d)) • (1 : Matrix I I (UltraGerm B.U ℂ)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply,smul_eq_mul,map_mul,one_apply,
        apply_ite (glow _),map_zero,map_one]
    rw [eq]
    exact Maps.one.smul _

omit [DecidableEq J] in
lemma cancel_split (a : Lamp.Aimed K N L) (tr : B.Trace K)
    {f : Ω → Matrix J I ℤ} {g : Ω → Matrix I J ℤ}
    {d : UltraGerm B.U ℤ} (hd : d ≠ 0) (he : K.log.Sub d)
    (eq : matrixGerm B.U g * matrixGerm B.U f = d • 1)
    {x y : Obj B (fun i => Labels ((H i).all (I × Bool)))}
    (hm : Obj.Map (fun i p => dual H f i (dual H g i p)) x y)
    {X : Pack B.U I} (hx : X.Valid N) (fix : x = L.obj H X ∨ y = L.obj H X) : y ≤ x := by
  induction d using Germ.inductionOn with
  | _ d =>
    have hs := scalar_map a hx H (d := d) he
    have e : ∀ᶠ i in B.U, g i * f i = d i • 1 :=
      matrixGerm_eq.mp (by rw [matrixGerm_mul, scalar_germ]; exact eq)
    apply cancel_dual tr H (d := d) he hd (hm.congr_eventually ?_)
    · rcases fix with rfl|rfl
      · exact Or.inl hs
      · exact Or.inr hs
    · filter_upwards [e] with i hi p
      exact (dual_mul H f g i p).trans (congrArg (fun m => dual H (fun _ => m) i p) hi)

variable [StateSpace.TensorFacts] [B.VanishingBatch]

lemma strict_of_mobile (tr : B.Trace K)
    (h : Lamp.Mobile K N ξ C L) (a : Lamp.Aimed K N L) (r : Lamp.Ranged N L)
    (q : Lamp.PreservesFlagLattice K N ξ L) : Lamp.Strict K N ξ L where
  inj {I J} _ _ _ _ {X Y H _} f hx hy hf hb hb' hwid := by
    apply strict_inj h a r q f hx hy hf hb hb' hwid
    obtain ⟨m,hw,eq⟩ := hf.retract
    obtain ⟨d,g,hd,he,hm,hv,hg⟩ := clear_rows hf.small hw eq
    obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
    have hg' := a.map H g hy (X.roof_valid N) ⟨hm,hv,fun i => (hy i).maps_roof⟩
    have hf' := a.map H f hx hy hf.toArrow
    exact cancel_split a tr hd he hg ((Obj.map_forward hf'.quasi t.u _).comp hg')
      (X.roof_valid N) (Or.inl rfl)
  onto {I J} _ _ _ _ {X Y H _} f hx hy hf hb hb' hwid := by
    apply strict_onto h a r q f hx hy hf hb hb' hwid
    obtain ⟨m,hw,eq⟩ := hf.split
    obtain ⟨d,g,hd,he,hm,hv,hg⟩ := clear_columns hf.small hw eq
    obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
    have hg' := a.map H g (Y.root_valid N) hx ⟨hm,hv,fun i => (hx i).maps_root⟩
    have hf' := a.map H f hx hy hf.toArrow
    exact cancel_split a tr hd he hg (hg'.comp (Obj.map_back hf'.quasi t.l _))
      (Y.root_valid N) (Or.inr rfl)

end AbsoluteHodge.Bridge.PP
