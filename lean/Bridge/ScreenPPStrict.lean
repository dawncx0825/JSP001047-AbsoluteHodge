module
public import Bridge.ScreenPPAimed

/-! For a strict injection or surjection apply the graph construction.
The meet and join identities reduce strictness on a wide band to bounds
at the upper and lower constant flags, respectively. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation FullBand DigitWindows

variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Digit] {B : Batch Ω} {t : Therm} {K : LogScale B.U} {N M : ℕ} {ξ : Splits} {C : ℝ}
    {H : Ω → Region}

lemma sep_link (R : Region) (f : Matrix J I ℤ) (x : Labels (R.all (I × Bool)))
    (y : Labels (R.all (J × Bool))) :
    R.sumCLabels I J (R.op (dbl (link f)ᵀ) ((R.sumCLabels I J).symm (x, y))) =
      (x + R.op (dbl fᵀ) y,y) := by
  let z : (I ⊕ J) × Bool → Word R := (R.sumCLabels I J).symm (x,y)
  change (I × Bool → Word R) at x
  change (J × Bool → Word R) at y
  have hl (j : I) (q : Bool) : z (.inl j,q) = x (j,q) := rfl
  have hr (j : J) (q : Bool) : z (.inr j,q) = y (j,q) := rfl
  apply Prod.ext
  · ext ⟨i,p⟩
    change (∑ k : (I ⊕ J) × Bool, ((dbl (link f)ᵀ ((.inl i), p) k : ℤ) : Word R) *
        z k) = x (i,p) + ∑ k : J × Bool, ((dbl fᵀ (i,p) k : ℤ) : Word R) * y k
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [hl,hr,link,dbl_apply,one_apply]
  · ext ⟨i,p⟩
    change (∑ k : (I ⊕ J) × Bool, ((dbl (link f)ᵀ ((.inr i), p) k : ℤ) : Word R) *
        z k) = y (i,p)
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp [hl,hr,link,dbl_apply,one_apply]

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
lemma dual_neg (H : Ω → Region) (f : Ω → Matrix J I ℤ) (i : Ω)
    (y : Labels ((H i).all (J × Bool))) :
    dual H (-f) i y = -dual H f i y := by
  change (J × Bool → Word (H i)) at y
  ext p
  change (∑ k, ((dbl (-(f i))ᵀ p k : ℤ) : Word (H i)) * y k) =
    -∑ k, ((dbl (f i)ᵀ p k : ℤ) : Word (H i)) * y k
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ⟨_,_⟩ _ => by rcases p with ⟨_,_⟩; simp [dbl_apply]; split <;> simp

lemma dual_one (H : Ω → Region) (i : Ω) (x : Labels ((H i).all (I × Bool))) :
    dual H (fun _ => (1 : Matrix I I ℤ)) i x = x := by
  change (I × Bool → Word (H i)) at x
  change (dbl (1 : Matrix I I ℤ)ᵀ).map Int.cast *ᵥ x = x
  rw [transpose_one, dbl_one, Matrix.map_one _ Int.cast_zero Int.cast_one,one_mulVec]

variable [FullBand.Numeric] [StateSpace.TensorFacts] [B.VanishingBatch] {L : Lamp B t}

omit [DecidableEq I] [DecidableEq J] in
lemma pair_band {X : Pack B.U I} {Y : Pack B.U J} (h : Lamp.Mobile K N ξ C L)
    (H : Ω → Region) (hx : X.Valid N) (hy : Y.Valid N) :
    L.obj H (X.pair Y) =
      ((L.obj H X).pack (L.obj H Y)).relabel (fun i => ((H i).sumCLabels I J).symm.toEquiv) := by
  rw [Lamp.obj,h.pair hx hy,onBand_ctensor]
  rfl

omit [DecidableEq I] [DecidableEq J] in
lemma pair_band_le {X X' : Pack B.U I} {Y Y' : Pack B.U J} (h : Lamp.Mobile K N ξ C L)
    (H : Ω → Region) (hx : X.Valid N) (hy : Y.Valid N)
    (hx' : X'.Valid N) (hy' : Y'.Valid N) :
    L.obj H (X.pair Y) ≤ L.obj H (X'.pair Y') ↔
      L.obj H X ≤ L.obj H X' ∧ L.obj H Y ≤ L.obj H Y' := by
  have hs : B.QuasiAdditiveEquiv (fun i => ((H i).sumCLabels I J).symm.toEquiv) := .addEquiv _
  rw [pair_band h H hx hy, pair_band h H hx' hy', Obj.relabel_le_relabel hs, Obj.pack_le_iff]

omit [StateSpace.TensorFacts] [B.VanishingBatch] in
lemma roof_bound {X : Pack B.U I} (h : Lamp.Aimed K N L) (H : Ω → Region)
    (hx : X.Valid N) : L.obj H X ≤ L.obj H (X.roof N) := by
  apply Obj.le_of_map_id
  refine (h.map H (fun _ => 1) hx (X.roof_valid N) ?_).congr (dual_one H)
  rw [matrixGerm_one]
  exact ⟨.sub_one,.one,fun r => (hx r).maps_roof⟩

omit [StateSpace.TensorFacts] [B.VanishingBatch] in
lemma root_bound {X : Pack B.U I} (h : Lamp.Aimed K N L) (H : Ω → Region)
    (hx : X.Valid N) : L.obj H (X.root N) ≤ L.obj H X := by
  apply Obj.le_of_map_id
  refine (h.map H (fun _ => 1) (X.root_valid N) hx ?_).congr (dual_one H)
  rw [matrixGerm_one]
  exact ⟨.sub_one,.one,fun r => (hx r).maps_root⟩

lemma strict_inj {X : Pack B.U I} {Y : Pack B.U J}
    (h : Lamp.Mobile K N ξ C L) (a : Lamp.Aimed K N L) (r : Lamp.Ranged N L)
    (q : Lamp.PreservesFlagLattice K N ξ L)
    (f : Ω → Matrix J I ℤ) (hx : X.Valid N) (hy : Y.Valid N)
    (hf : X.Inj K ξ Y (matrixGerm B.U f))
    (hb : InScale M X.wt) (hb' : InScale M Y.wt) (hwid : Wide B N M H)
    (hu : (L.obj H Y).forward (dual H f) t.u ≤ L.obj H (X.roof N)) :
    (L.obj H Y).forward (dual H f) t.u = L.obj H X := by
  have hf' := a.map H f hx hy hf.toArrow
  refine le_antisymm ?_ (hf'.le_forward (r.band H X).upper)
  obtain ⟨Z,hz,hZv,arrow,joint,low⟩ := hf.canopy hx hy
  have xr := X.roof_valid N
  have yr := Y.root_valid N
  have bound : InScale M Z.wt := by rw [hz]; rintro (i|j); exact hb i; exact hb' j
  have meet := q.meet_obj hZv (xr.pair yr) hz joint bound hwid
  have hl : Z.low ((X.roof N).pair (Y.root N)) = X.pair (Y.root N) :=
    congrArg₂ Pack.mk hz (funext low)
  rw [hl] at meet
  let b := (L.obj H Y).forward (dual H f) t.u
  let E := fun i => ((H i).sumCLabels I J).symm
  have s : B.QuasiAdditiveEquiv (fun i => (E i).toEquiv) := .addEquiv _
  let c := (b.pack (L.obj H (Y.root N))).relabel (fun i => (E i).toEquiv)
  suffices hc : c ≤ L.obj H (X.pair (Y.root N)) by
    rw [pair_band h H hx yr, Obj.relabel_le_relabel s, Obj.pack_le_iff] at hc
    exact hc.1
  rw [← meet]
  refine le_inf ?_ ?_
  · have hm := a.map H (fun i => link (f i)) (xr.pair hy) hZv (by rw [link_germ]; exact arrow)
    rw [pair_band h H xr hy, Obj.map_to_relabel s] at hm
    apply Obj.le_of_map_id
    apply (Obj.map_to_relabel s).mpr
    have y := (Obj.map_snd _ _).comp hm
    have x := ((Obj.map_fst _ _).comp hm).anti_right hu
    have fy := (Obj.map_forward hf'.quasi t.u _).comp y
    refine ((x.sub fy).pair (y.anti_right (root_bound a H hy))).congr ?_
    intro i z
    obtain ⟨⟨p,w⟩,rfl⟩ := (E i).surjective z
    change let v := (H i).sumCLabels I J ((H i).op (dbl (link (f i))ᵀ) (E i (p,w)))
           (v.1 - dual H f i v.2,v.2) = (E i).symm (E i (p,w))
    dsimp [E]
    rw [sep_link]
    exact Prod.ext (add_sub_cancel_right ..) rfl
  · rw [pair_band h H xr yr,Obj.relabel_le_relabel s,Obj.pack_le_iff]
    exact ⟨hu,le_rfl⟩

lemma strict_onto {X : Pack B.U I} {Y : Pack B.U J}
    (h : Lamp.Mobile K N ξ C L) (a : Lamp.Aimed K N L) (r : Lamp.Ranged N L)
    (q : Lamp.PreservesFlagLattice K N ξ L)
    (f : Ω → Matrix J I ℤ) (hx : X.Valid N) (hy : Y.Valid N)
    (hf : X.Onto K ξ Y (matrixGerm B.U f))
    (hb : InScale M X.wt) (hb' : InScale M Y.wt) (hwid : Wide B N M H)
    (hl : L.obj H (Y.root N) ≤ (L.obj H X).back (dual H f) t.l) :
    (L.obj H X).back (dual H f) t.l = L.obj H Y := by
  have hf' := a.map H f hx hy hf.toArrow
  refine le_antisymm (hf'.back_le (r.band H Y).lower) ?_
  obtain ⟨Z,hz,hZv,arrow,joint,high⟩ := hf.canopy hx hy
  have xr := X.roof_valid N
  have yr := Y.root_valid N
  have bound : InScale M Z.wt := by rw [hz]; rintro (i|j); exact hb i; exact hb' j
  have join := q.join_obj hZv (xr.pair yr) hz joint bound hwid
  have hu : Z.high ((X.roof N).pair (Y.root N)) = (X.roof N).pair Y :=
    congrArg₂ Pack.mk hz (funext high)
  rw [hu] at join
  let b := (L.obj H X).back (dual H f) t.l
  let E := fun i => ((H i).sumCLabels I J).symm
  have s : B.QuasiAdditiveEquiv (fun i => (E i).toEquiv) := .addEquiv _
  let c := ((L.obj H (X.roof N)).pack b).relabel (fun i => (E i).toEquiv)
  suffices hc : L.obj H ((X.roof N).pair Y) ≤ c by
    rw [pair_band h H xr hy, Obj.relabel_le_relabel s, Obj.pack_le_iff] at hc
    exact hc.2
  rw [← join]
  refine sup_le ?_ ?_
  · have hm := a.map H (fun i => link ((-f) i)) hZv (hx.pair yr) (by rw [link_germ]; exact arrow)
    rw [pair_band h H hx yr, Obj.map_from_relabel s] at hm
    apply Obj.le_of_map_id
    apply (Obj.map_from_relabel s).mpr
    have x := (Obj.map_fst (L.obj H (X.roof N)) b).anti_right (roof_bound a H hx)
    have y := Obj.map_snd (L.obj H (X.roof N)) b
    have fy := (Obj.map_back hf'.quasi t.l _).comp y
    refine (hm.comp ((x.add fy).pair (y.anti_right hl))).congr ?_
    rintro i ⟨p,w⟩
    apply (E i).symm.injective
    change (H i).sumCLabels I J ((H i).op (dbl (link ((-f) i))ᵀ) (E i (p + dual H f i w,w))) =
      (E i).symm (E i (p,w))
    rw [show E i = ((H i).sumCLabels I J).symm from rfl,sep_link]
    change (p + dual H f i w + dual H (-f) i w,w) = _
    rw [dual_neg, add_neg_cancel_right]
    exact (AddEquiv.symm_apply_apply _ _).symm
  · rw [pair_band h H xr yr,Obj.relabel_le_relabel s,Obj.pack_le_iff]
    exact ⟨le_rfl,hl⟩

end AbsoluteHodge.Bridge.PP
