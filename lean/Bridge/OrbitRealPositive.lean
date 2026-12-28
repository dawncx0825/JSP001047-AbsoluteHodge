module
public import Bridge.OrbitRealBertiniAmple
public import Bridge.OrbitRealCentered
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed

/-! Noether normalization with enough positivity for all prescribed
layers. Adapted from FamSeed.exists_frameMap and FamSeed.exists_seed.
The power is chosen before normalization. -/
@[expose] public noncomputable section
set_option maxHeartbeats 950000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits SFT Scheme.Hom Filter
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation LineBundle

variable {F : Farm} {J : Type} [Fintype J] (M : J → F.X.X.Line)

private theorem positive :
    ∃ x : FrameMap F, IsFinite (prod.lift F.X.π x) ∧ Surjective (prod.lift F.X.π x) ∧
      (∀ z, x z ∈ PSpace.chart 0 → z ∈ F.W) ∧ High F (simplex x) ∧
      Framing F (x.lineMap (PSpace.O1 _)) ∧
      ∀ j, (bundle x * (M j)⁻¹).IsVeryAmple F.X.π := by
  have := IsProjective.isProper F.X.π
  obtain ⟨L,h,v,hv,_,van,hd⟩ := exists_first F
  have am := h.1.isAmple.pow (by omega : 0 < F.r+2)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 2).and (eventually_all.mpr
    fun j => am.eventually_isVeryAmple_mul (M j)⁻¹ F.X.π)).exists
  have p : 0 < n := by omega
  have dense : Dense (F.X.X.unitOpen (v ^ n) : Set F.X.X) := by
    rw [Scheme.unitOpen_pow _ _ p.ne']
    exact hd
  obtain ⟨t,ht,e0,f,s⟩ :=
    (h.pow p).1.noether_normalization F.X.π (dimension F) (hv.pow n) dense
  let hc := ht.hasCoords
  have e := (hc.lineMap_isomorphic ht.reg).symm
  refine ⟨ht.hom,f,s,fun z hz => van z ((isUnit_pow_iff p.ne').mp (by have h0 : IsUnit (t 0 z) := (hc.mem_chart _ z).mp hz; rw [e0] at h0;exact h0)),
    ?_,(h.pow p).of_iso e,?_⟩
  · intro z hz
    have hHigh : High F (t 0) := by rw [e0];exact high_pow (fun z hz => F.W_le_U (van z hz)) hn
    apply Ideal.mem_of_dvd _ _ (hHigh z hz)
    apply map_dvd (Pi.evalRingHom F.X.X.Os z)
    change _ ∣ ht.hom.rawMap (∏ i, PSpace.X i)
    refine dvd_trans ?_ (map_dvd ht.hom.rawMap (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)))
    rw [← hc.unit_mul]
    simp
  · intro j
    rw [bundle,map_pow]
    have hh := hn' j
    rw [← pow_mul,Nat.mul_comm,pow_mul] at hh
    exact hh.of_isomorphic ((e.pow _).mul (.refl _))

theorem positive_seed :
    ∃ (σ : Type) (_ : Fintype σ) (R : Seed F σ),
      ∀ j, (bundle R.x * (M j)⁻¹).IsVeryAmple F.X.π := by
  classical
  obtain ⟨x,fin,sur,first,high,hx,hM⟩ := positive M
  let L := x.lineMap (PSpace.O1 _)
  have eL : bundle x = L ^ (F.r+2) := map_pow ..
  obtain ⟨ha,w,rw',wu⟩ := hx
  obtain ⟨ι,_,s,hs,emb⟩ := isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  obtain ⟨g,rg,trans⟩ := exists_transverse (L := bundle x) (by rw [eL]; exact ha.pow (by omega))
  let wRaw : F.X.X.Raw := w
  let b : F.X.X.Raw := wRaw ^ (F.r+2)
  let wPow : F.X.X.Raw := wRaw ^ F.r
  let h (j : Option (Fin 2 → ι)) : F.X.X.Raw :=
    j.elim (simplex x) fun j => (∏ k, s (j k)) * wPow
  have bu z : IsUnit (b z) ↔ z ∈ F.U := (isUnit_pow_iff (by omega)).trans (wu z)
  refine ⟨_,inferInstance,⟨x,fin,sur,first,b,g,h,eL.symm ▸ rw'.pow _,rg,
    ?_,bu,high_pow (fun z => (wu z).mp) (by omega),?_,⟨none,rfl⟩,trans,?_⟩,hM⟩
  · rintro (_|j)
    · exact reg_simplex x
    have p : (L ^ 2).Reg (∏ k, s (j k)) := by
      rw [pow_two, Fin.prod_univ_two]
      exact (hs.reg _).mul (hs.reg _)
    rw [eL, pow_add, mul_comm]
    exact p.mul (rw'.pow _)
  · rintro (_|j)
    · exact high
    intro z hz
    exact Ideal.mul_mem_left _ _ (high_pow (fun z => (wu z).mp) F.lower z hz)
  · have := affineMap_mono hs.hom
    let inv : F.X.X.Raw := F.X.X.rinv b
    let u := (affineMap F).rawMap (wPow * inv)
    have hu z : IsUnit (u z) := by
      refine (isUnit_rawMap ..).mpr ?_
      have wz := (wu _).mpr (affineMap_mem F z)
      have bz := (bu _).mpr (affineMap_mem F z)
      exact (wz.pow F.r).mul (.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv bz)))
    apply (renders_quadratic (hs.hasCoords.comp (affineMap F)) _ hu).of_subfamily
    exact fun j => ⟨some j, by simp [u, h, mul_assoc, inv]⟩

end AbsoluteHodge.Bridge.Disk.Layers
