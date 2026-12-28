module
public import Bridge.KernelRead
/-! Change the coefficient ring to the complex numbers without
changing the moving equation, its linear system, or the time coordinate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1100000
variable {R : Type} [CommRing R] (s : R →+* ℂ) (Y : SchFT R)
local notation "Z" => Y.baseChange (Sp.map s)
local notation "k" => SFT.Cart.hom (Y.cart (Sp.map s))

theorem lifted :
    ∃ f : (family (Z)).X ⟶ (family Y).X,
      IsPullback f (family (Z)).π (family Y).π (Sp.map (mapRingHom s)) ∧
      f ≫ projY Y = projY (Z) ≫ (k) ∧ f.rawMap (time Y) = time (Z) := by
  have line_eq : Sp.map (mapRingHom s) ≫ Sp.map (Polynomial.C : R →+* R[X]) =
      Sp.map (Polynomial.C : ℂ →+* ℂ[X]) ≫ Sp.map s := by
    rw [← Sp.map_comp,← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun a => map_C s)
  let q := (Y.cart (Sp.map (Polynomial.C : R →+* R[X]))).pb
  have p := ((Z).cart (Sp.map (Polynomial.C : ℂ →+* ℂ[X]))).pb.paste_horiz
    (Y.cart (Sp.map s)).pb
  have e : (projY (Z) ≫ (k)) ≫ Y.π = ((family (Z)).π ≫ Sp.map (mapRingHom s)) ≫
      Sp.map (Polynomial.C : R →+* R[X]) := by
    rw [Category.assoc (family (Z)).π,line_eq]
    exact p.w
  let f := q.lift _ _ e
  have ef : f ≫ projY Y = projY (Z) ≫ (k) := q.lift_fst ..
  have es : f ≫ (family Y).π = (family (Z)).π ≫ Sp.map (mapRingHom s) := q.lift_snd ..
  refine ⟨f,IsPullback.of_right ?_ es q,ef,?_⟩
  · rw [ef,line_eq]
    exact p
  · rw [time,← comp_spCoord,es,spCoord_comp_map,coe_mapRingHom,map_X]

theorem changed_eqn {f : (family (Z)).X ⟶ (family Y).X}
    (ef : f ≫ projY Y = projY (Z) ≫ (k)) (et : f.rawMap (time Y) = time (Z))
    (b g h : Y.X.Raw) (u : (family Y).X.Raw) :
    f.rawMap (equation Y b g h u) =
      equation (Z) ((k).rawMap b) ((k).rawMap g) ((k).rawMap h) (f.rawMap u) := by
  have e (v) : f.rawMap ((projY Y).rawMap v) = (projY (Z)).rawMap ((k).rawMap v) := by
    rw [← RingHom.comp_apply,← comp_rawMap,ef,comp_rawMap,RingHom.comp_apply]
  simp only [equation,arc,map_add,map_mul,map_sub,map_one,map_pow,e,et]

theorem changed_point (z : ℂ) :
    (Sp.map (mapRingHom s)).pt (atTime (RingHom.id ℂ) z) = atTime s z := by
  rw [atTime,Sp.map_pt,Sp.toRingHom_pt,atTime]
  apply congrArg Sp.pt
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C,RingHom.id_apply]
  · simp only [RingHom.comp_apply,coe_mapRingHom,map_X,coe_eval₂RingHom,eval₂_X]

#print axioms lifted
#print axioms changed_eqn
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
