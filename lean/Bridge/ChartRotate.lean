module
public import Bridge.ChartSlope
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())


def two {T : Scheme.{0}} (D J : T.IdealSheafData) : Option Unit → T.IdealSheafData :=
  fun i => Option.elim i J (fun _ => D)

theorem both (D J E : Y.X.IdealSheafData) (z : Y.X) (sn : Y.π.SNCAt z (two D J))
    (a b c : Y.X.Os z) (ma : ¬ IsUnit a) (mb : ¬ IsUnit b)
    (da : J.stalk z = Ideal.span {a}) (db : D.stalk z = Ideal.span {b})
    (ea : E.stalk z = Ideal.span {a+c*b}) : Y.π.SNCAt z (two D E) := by
  let u := fun i : Option Unit => Option.elim i (a+c*b) fun _ => b
  have h (i) : (two D J i).stalk z = Ideal.span {Option.elim i a (fun _ => b)} := by
    cases i
    · exact da
    · exact db
  have hc : Y.π.Coord z u := by
    apply sn.coord_of_span (e := id) Function.injective_id
    · simp only [support_iSup,TopologicalSpace.Closeds.mem_iInf]
      intro j
      rw [mem_support_iff_stalk_ne_top,h,ne_eq,Ideal.span_singleton_eq_top]
      cases j
      · exact ma
      · exact mb
    · rw [stalk_iSup]
      simp only [id_eq,h]
      exact span_replace a b c
  refine SNCAt.of_coord (D := two D E) (x := z) (f := Y.π) (fun j => ((two D E j).qcAt_stalk z).fgAt) hc
    (e := fun j => j.val) Subtype.val_injective ?_
  rintro ⟨(_ | _),_⟩
  · exact ea
  · exact db

theorem outside (D E : Y.X.IdealSheafData) (z : Y.X)
    (a b : Y.X.Os z) (mb : IsUnit b)
    (db : D.stalk z = Ideal.span {b}) (ea : E.stalk z = Ideal.span {a})
    (hc : Y.π.Coord z (fun _ : Unit => a)) : Y.π.SNCAt z (two D E) := by
  have h (j : active z (two D E)) : j.val = none := by
    rcases j with ⟨(_|k),u⟩
    · rfl
    exact ((mem_support_iff_stalk_ne_top D).mp u (db.trans (Ideal.span_singleton_eq_top.mpr mb))).elim
  refine SNCAt.of_coord (fun j => ((two D E j).qcAt_stalk _).fgAt) hc
    (e := fun _ => ()) (fun j k _ => Subtype.ext ((h j).trans (h k).symm)) ?_
  intro j
  rw [h j];exact ea

#print axioms both
#print axioms outside
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
