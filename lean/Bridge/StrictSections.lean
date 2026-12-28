module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-! Split an inclusion and a quotient strictly at a single mark. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Module Matrix
open OAI.NumberTheory PadicHodge Transcendence.PeriodBounds.FlagInterpolation

section
variable {E H : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] {F : ℤ → Submodule ℂ E} {G : ℤ → Submodule ℂ H}

theorem filtered_section (hf : Antitone F) (hg : FiniteFiltration G)
    (f : E →ₗ[ℂ] H) (im : ∀ i, (F i).map f = G i) :
    ∃ r : H →ₗ[ℂ] E, (∀ i, G i ≤ (F i).comap r) ∧ f.comp r = LinearMap.id := by
  classical
  obtain ⟨b,w,ad⟩ := hg.adapted (Module.finBasis ℂ H)
  have lift (j) : ∃ x, x ∈ F (w j) ∧ f x = b j := by
    have mem := ad.mem j
    rw [← im] at mem
    exact mem
  choose v hv e using lift
  refine ⟨b.constr ℂ v,?_,?_⟩
  · intro i
    rw [ad.span hg i,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,Basis.constr_basis]
    exact hf j.property (hv _)
  apply b.ext
  intro j
  simp [e]

theorem filtered_retraction (hg : FiniteFiltration G)
    (f : E →ₗ[ℂ] H) (inj : Function.Injective f) (pre : ∀ i, (G i).comap f = F i) :
    ∃ r : H →ₗ[ℂ] E, (∀ i, G i ≤ (F i).comap r) ∧ r.comp f = LinearMap.id := by
  let U := LinearMap.range f
  let q := U.mkQ
  have qg : FiniteFiltration (fun i => (G i).map q) := by
    obtain ⟨a,ha⟩ := hg.high
    obtain ⟨b,hb⟩ := hg.low
    exact ⟨fun _ _ hij => Submodule.map_mono (hg.anti hij),
      ⟨a,by simp [ha]⟩,⟨b,by rw [hb,Submodule.map_top,LinearMap.range_eq_top];exact U.mkQ_surjective⟩⟩
  obtain ⟨s,hs,eq⟩ := filtered_section hg.anti qg q (fun _ => rfl)
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have inv (x) : l (f x) = x := LinearMap.congr_fun hl x
  let p : H →ₗ[ℂ] H := LinearMap.id - s.comp q
  have mem (y : H) : p y ∈ LinearMap.range f := by
    change p y ∈ U
    rw [← Submodule.ker_mkQ U,LinearMap.mem_ker]
    change q (y - s (q y)) = 0
    rw [map_sub,show q (s (q y)) = q y from LinearMap.congr_fun eq _,sub_self]
  refine ⟨l.comp p,?_,?_⟩
  · intro i y hy
    rw [← pre]
    change f (l (p y)) ∈ G i
    have idp : f (l (p y)) = p y := by
      obtain ⟨x,hx⟩ := mem y
      rw [← hx,inv]
    rw [idp]
    exact (G i).sub_mem hy (hs i (show q y ∈ (G i).map q from ⟨y,hy,rfl⟩))
  apply LinearMap.ext
  intro x
  have zero : q (f x) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ⟨x,rfl⟩
  change l (f x - s (q (f x))) = x
  rw [zero,map_zero,sub_zero,inv]

end
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {F : Tape ℂ m} {G : Tape ℂ n} {A : Matrix n m ℂ}

omit [DecidableEq m] in
theorem strict_push (hf : Antitone F) (hg : FiniteFiltration G) (e : push A F = G) :
    ∃ B, Maps G F B ∧ A * B = 1 := by
  obtain ⟨s,hs,h⟩ := filtered_section hf hg A.mulVecLin (congrFun e)
  refine ⟨LinearMap.toMatrix' s,?_,?_⟩
  · intro i v hv
    rw [LinearMap.toMatrix'_mulVec]
    exact hs i hv
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
  exact LinearMap.congr_fun h _

theorem strict_pull (hg : FiniteFiltration G) (hi : Function.Injective A.mulVec)
    (e : pull A G = F) : ∃ B, Maps G F B ∧ B * A = 1 := by
  obtain ⟨s,hs,h⟩ := filtered_retraction hg A.mulVecLin hi (congrFun e)
  refine ⟨LinearMap.toMatrix' s,?_,?_⟩
  · intro i v hv
    rw [LinearMap.toMatrix'_mulVec]
    exact hs i hv
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
  exact LinearMap.congr_fun h _

end AbsoluteHodge.Bridge.OrbitFrame
