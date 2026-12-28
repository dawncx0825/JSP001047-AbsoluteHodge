module
public import Bridge.Equivariant
public import FixedBridge.Ready
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketEcho
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! Adapted from OpenAI/math 25d68c07, MumfordTate/B/PacketConclusion.
Only the two Galois identities and the unfiltered period matrix enter agreement. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Unfiltered
open OAI.NumberTheory.Transcendence MumfordTate MumfordTate.B Matrix
open Groups Deep Arith.Local

variable {p : Nat.Primes}

def scope (η : Cyclo p qbar) : Scope p := ⟨pSlot,tSlot η⟩

section
variable {T : Type} [Fintype T] [DecidableEq T]

def col (v : T → ℚ) (D : Type) [CommRing D] [Algebra ℚ D] : T → D :=
  algebraMap _ D ∘ v

omit [Fintype T] [DecidableEq T] in
lemma map_col {D D' : Type} [CommRing D] [CommRing D'] [Algebra ℚ D] [Algebra ℚ D']
    (f : D →+* D') (v : T → ℚ) : f ∘ col v D = col v D' :=
  funext fun i => DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ D))
    (algebraMap ℚ D')) (v i)

lemma agreement {X : Sys ⊥ T} (h : X.EquivariantPeriod) (v : T → ℚ)
    (hx : ∀ σ, (X.rho p σ).val *ᵥ col v ℂ = col v ℂ) :
    ∃ c, ∀ ι, (X.pp p ι).val *ᵥ col v ℂ = pSlot ι ∘ c := by
  have he (σ : GK ⊥) : (X.rhoAdic p σ).val *ᵥ col v ℚ_[p] = col v ℚ_[p] := by
    apply (stdEmb p).injective.comp_left
    have he : (X.rhoAdic p σ).val.map (stdEmb p) = (X.rho p σ).val :=
      congrArg Units.val (h.etale.map_rhoAdic p σ)
    beta_reduce
    rw [cast_mulVec,map_col,he,hx]
  let ι := (IsAlgClosed.lift : qbar →ₐ[ℚ] Qpbar p).toRingHom
  let w := (X.ppD p ι).val *ᵥ col v (BD p)
  have same (κ) : (X.ppD p κ).val *ᵥ col v (BD p) = w := by
    obtain ⟨σ,rfl⟩ := exists_gq_comp ι κ
    let τ : GK ⊥ := ⟨σ, by rw [GK_bot]; exact Subgroup.mem_top σ⟩
    rw [show X.ppD p _ = _ from h.pre p ι τ, Units.val_mul, ← mulVec_mulVec]
    have hw := congrArg (algebraMap _ (BD p) ∘ ·) (he τ)
    rw [cast_mulVec,map_col] at hw
    exact congrArg ((X.ppD p ι).val *ᵥ ·) hw
  have fixed (g : GQp p) : (BD.act g).toRingHom ∘ w = w := by
    conv => lhs; unfold w; rw [cast_mulVec,map_col]
    have hw := same (g.toRingHom.comp ι)
    rw [h.post] at hw
    exact hw
  choose c hc using fun i => BD.mem_qp_of_fixed (w i) (fun g => congrFun (fixed g) i)
  refine ⟨c, fun κ => ?_⟩
  rw [← h.ppD_val p κ, ← map_col (pEmbed p κ), ← cast_mulVec,same]
  exact funext fun i => congrArg (pEmbed p κ) (hc i).symm

end

lemma scope_agrees {geo : GeoPred} (h : AllRat geo (fun _ _ _ X => X.EquivariantPeriod))
    (η : Cyclo p qbar) : (scope η).Agrees geo := by
  intro T _ _ X hx v hv
  have hr (i) : v i ∈ Set.range (algebraMap ℚ ℂ) :=
    isRationalPoint_iff.mp (fun σ h => congrFun (hv σ h) i)
  choose u hu using hr
  rw [← show col u ℂ = v from funext hu]
  exact agreement (h X hx) u

def Criterion : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit),
    GeoClosed geo → t.EtTate →
    M.Measures geo t BAppend →
    TateSquare t →
    AllRat geo (fun _ _ _ X => X.EquivariantPeriod) →
    FixedVectorAll geo

theorem fixed : Criterion := by
  let : VerticalPoles := VerticalPoles.assembled
  let : PX.Jumps := PX.Jumps.assembled
  have dp : Dispatch := Dispatch.assembled
  have pf : Preface := Preface.assembled
  intro geo t cl et measures sq dr
  choose η hη using sq
  refine pf geo t BAppend (fun p => scope (η p)) cl et measures hη
    (fun p => scope_agrees dr _) ?_
  intro p T U F _ _ _ _ _ _ s X C ρ _ append lit
  obtain ⟨dec,R,r,val,tables⟩ := append
  obtain ⟨xs⟩ : Nonempty (RootsOf p R.base.x) := inferInstance
  exact dp s (address r) (cycQ_surjective p) lit.arch lit.carries dec val
    (s.echo ⟨xs,η p⟩ lit.pad tables)

end AbsoluteHodge.Bridge.Unfiltered
