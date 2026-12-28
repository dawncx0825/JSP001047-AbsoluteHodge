module
public import Bridge.OrbitRealReachFiber

/-! Coefficient-conjugate Puiseux branches at a single generic base mark suffice to produce transport along every étale path. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    (D : Centers T) {x y z : C.sky}

namespace Matches

theorem motion (x y : C.sky) : Matches D (x := x) (y := y) (walk (base x) (base y))
    (walk (edge T x) (edge T y)) := fun B => (D B).moves x y

theorem algebraic {σ : ℂ →+* ℂ} (k : ∀ a, σ (H.loc (base x) a) = H.loc (base y) a)
    {b : EdgeRoute T x y}
    (h : Transports (C.setting (base x) x.val.2) (C.setting (base y) y.val.2) σ b) :
    Matches D (x := x) (y := y) (H.via σ k) b := by
  intro B u
  apply Sol.ext; intro i
  exact DFunLike.congr_fun (((D B).acts _ _ _ k u (b.sol u) (h.followsTrSol ((EtalePathAction.read _).symm u))).trans
    (Hall.sol_via σ k _).symm) i

theorem lift (x y : C.sky) (a : BaseRoute x y) :
    ∃ b : EdgeRoute T x y, Matches D a b := by
  obtain ⟨s,hs⟩ := H.dense_loc_injective.nonempty
  obtain ⟨t,ht⟩ := C.exists_good T.cusp s
  let z : C.sky := ⟨(s,t),ht⟩
  let p := walk (base x) (base z)
  let q := walk (base z) (base y)
  let r : BaseRoute z z := (p.symm.trans a).trans q.symm
  obtain ⟨σ,k,hσ⟩ := H.via_full (x := H.loc (base z)) (y := H.loc (base z)) hs hs r
  obtain ⟨b,hb⟩ := PP.transports_route (C.conjugate_setting (σ := σ.toRingHom) k t t) (T.reports ht) (T.reports ht)
  have h : Matches D (x := z) (y := z) r b := by
    rw [← hσ]
    exact algebraic D (x := z) (y := z) (σ := σ.toRingHom) k hb
  have f := trans D (trans D (motion D x z) h) (motion D z y)
  refine ⟨((walk (edge T x) (edge T z)).trans b).trans (walk (edge T z) (edge T y)),?_⟩
  convert f using 1 <;> try rfl
  change a = (p.trans ((p.symm.trans a).trans q.symm)).trans q
  rw [← Site.FPath.trans_assoc,← Site.FPath.trans_assoc,Site.FPath.trans_symm,
    Site.FPath.refl_trans,Site.FPath.trans_assoc,Site.FPath.symm_trans,Site.FPath.trans_refl]

end Matches

end AbsoluteHodge.Bridge.Disk.Shore
