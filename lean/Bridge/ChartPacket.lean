module
public import Bridge.ChartMove
public import Bridge.ChartParam
import OAI.NumberTheory.Transcendence.Geo.An.Proper
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies IteratedPeriods
set_option maxHeartbeats 1400000
variable {W : Hall} {M : AffineCompactification W.A}
    {L : (ambient M).X.Line} {d : Option ι → (ambient M).X.Raw}
local notation "X₁" => ambient M
local notation "c₁" => SFT.cart (X₁) (Sp.map W.a.toRingHom)
local notation "Z₁" => SFT.baseChange (X₁) (Sp.map W.a.toRingHom)
local notation "d₁" => fun i => Scheme.Hom.rawMap (SFT.Cart.hom (c₁)) (d i)

local notation "R₀" => MvPolynomial (Option ι) ℂ
local notation "a₀" => (MvPolynomial.C : ℂ →+* R₀)
local notation "D₀" => SFT.baseChange (Z₁) (Sp.map a₀)
local notation "P₀" => SFT.Cart.hom (SFT.cart (Z₁) (Sp.map a₀))
local notation "τ₀" => Sp.pt (RingHom.id ℂ)
local notation "T₁" => cone W M d


theorem through_connected [Connectivity] {D : Space ι} {U : Set (Space ι)} (h : Through D U) :
    ∃ T ⊆ U, Through D T ∧ IsOpen T ∧ IsPathConnected T := by
  obtain ⟨p,hp,ok⟩ := h
  let T := {x : Space ι | MvPolynomial.aeval (component x) p ≠ 0}
  have c : Continuous (fun x : Space ι => MvPolynomial.aeval (component x) p) :=
    by simp only [MvPolynomial.aeval_eq_eval];exact p.continuous_eval.comp cont_component
  refine ⟨T,fun x hx => ok _ hx,⟨p,hp,fun _ hx => hx⟩,isOpen_ne_fun c continuous_const,D,hp,?_⟩
  intro y hy
  let B₁ := Params (Option ι) ℂ
  let j := fun x : Space ι => Params.mkPt (τ₀) (component x)
  let k : B₁.ratPt → Space ι := fun z =>
    (fun i => Params.coord z (some i),Params.coord z none)
  have ck : Continuous k :=
    (continuous_pi fun i => (continuous_apply (some i)).comp continuousCoords).prodMk
      ((continuous_apply (none : Option ι)).comp continuousCoords)
  have eq (x) : k (j x) = x := by simp [k,j,component]
  have mem (z : B₁.ratPt) : z.val.support ∈ PrimeSpectrum.basicOpen p ↔ k z ∈ T := by
    have e : component (k z) = Params.coord z := by funext i; cases i <;> rfl
    rw [Params.mem_basicOpen]
    change _ ↔ MvPolynomial.aeval _ _ ≠ 0
    rw [e,MvPolynomial.aeval_eq_eval]
  obtain ⟨γ,hγ⟩ := joinedIn_open (X := B₁) (PrimeSpectrum.basicOpen p) (j D) (j y)
    ((mem _).mpr (by rw [eq];exact hp)) ((mem _).mpr (by rw [eq];exact hy))
  exact ⟨(γ.map ck).cast (eq D).symm (eq y).symm,fun t => (mem _).mp (hγ t)⟩

theorem packet [Connectivity] [AnalyticMoves] [IsProper (ambient M).π]
    (S : System (X₁) L d) {D : Space ι} (cut : Through D (Chart.regular (X₁) W.a.toRingHom d)) :
    ∃ G : VanPacket (T₁) (Space ι), (∀ x, G.f x = x.val.2) ∧
      IsOpen G.good ∧ Through D G.good ∧ IsPathConnected G.good ∧
      G.good ⊆ Chart.regular (X₁) W.a.toRingHom d ∧ G.marked = ∅ := by
  obtain ⟨U,sub,c,o,k⟩ := through_connected cut
  refine ⟨⟨⟨_,continuous_subtype_val.snd⟩,U,∅,proper S,?_,inferInstance,?_⟩,fun _ => rfl,o,c,k,sub,rfl⟩
  · infer_instance
  · intro x hx
    obtain ⟨J,sn,st⟩ := sub hx
    exact move S x st (sn.sncAt _)

#print axioms through_connected
#print axioms packet
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
