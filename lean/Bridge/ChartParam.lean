module
public import Bridge.ChartThrough
public import Bridge.ChartLine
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

open Scheme.IdealSheafData
variable {d : Option ι → X.X.Raw} (S : System X L d)
    (r : K →+* ℂ) [IsProper X.π]

include S in
theorem System.principal (v : Space ι) (h : v ∈ Chart.regular X r d) :
    Through v (Chart.regular X r d) := by
  obtain ⟨J,sn,st⟩ := h
  let c := X.cart (Sp.map r)
  let Z := X.baseChange (Sp.map r)
  have : IsProper Z.π := MorphismProperty.of_isPullback (P := @IsProper) c.pb inferInstance
  let a := fun i => c.hom.rawMap (d i)
  obtain ⟨I,hI⟩ := Scheme.IdealSheafData.exists_ideal_line
    (reg_total (Y := Z) (d := a) (fun i => (S.reg i).pull c.hom))
  obtain ⟨p,hp,h⟩ := stable (Y := Z) a (v := component v) sn st hI
  have ev (w : Space ι) : MvPolynomial.aeval (component w) p =
      MvPolynomial.eval (component w) p := congrFun (MvPolynomial.aeval_eq_eval _) _
  refine ⟨p,by rwa [ev],fun w hw => ?_⟩
  rw [ev] at hw
  exact valid hI h _ hw

omit [IsProper X.π] in
theorem System.at_member [Algebra ℚ K] (s : K →ₐ[ℚ] ℂ) (base : ∀ t, s t = r t)
    {D : Data ι K} {J : X.X.IdealSheafData} (h : X.π.SNC (fun _ : Unit => J))
    (st : ∀ z, J.stalk z = Ideal.span {linearSection X d D z}) :
    atPoint s D ∈ Chart.regular X r d := by
  let c := X.cart (Sp.map r)
  refine ⟨J.comap c.hom,h.baseChange c.pb,?_⟩
  intro z
  have e : r ∘ component D = component (atPoint s D) := by
    funext i
    cases i <;> simp [component,atPoint,base]
  rw [stalk_section c.hom st,linearSection,coeff_pull c.pb,e]
  rfl

include S in
theorem at_last {J : X.X.IdealSheafData} (h : X.π.SNC (fun _ : Unit => J))
    (st : ∀ z, J.stalk z = Ideal.span {d none z})
    [Algebra ℚ K] (s : K →ₐ[ℚ] ℂ) (base : ∀ t, s t = r t) :
    Through (atPoint s (atIndex (none : Option ι))) (Chart.regular X r d) := by
  apply System.principal S
  apply System.at_member r s base h
  rw [linear_at]
  exact st

#print axioms at_last
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
