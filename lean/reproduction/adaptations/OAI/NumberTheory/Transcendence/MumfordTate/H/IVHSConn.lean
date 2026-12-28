module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSReduction
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSLineData
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSRoof
public import OAI.NumberTheory.Transcendence.Geo.Katz.HConn

/-!
# Katz connection on a line

We supply the differential input of the reduction. Define the connection
through the one-term diagram, and use the regularity of dt. Transfer to
the single-scheme jet roof. Filtered transversality follows, and the
lifting criterion of the filtered roof can be applied.

We set up the one-term-diagram wrappers also for later comparison to the
disk. `Conn.conn` is the transport of `katz` along `Conn.eval`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

namespace Conn

open LogFam LogSch Function

section Vertex

variable {J : Type*} [Category* J]

def vertex (F : Jᵒᵖ ⥤ Cx.{0}) (i : J) (n : ℤ) :
    ((Cell.single i).coh F).H n ≃+ (F.obj (.op i)).H n :=
  Cx.isoHEquiv (Cell.cohSingleIso F i) n

def conj (F : Jᵒᵖ ⥤ Cx.{0}) (i : J) (n : ℤ)
    (d : AddMonoid.End (((Cell.single i).coh F).H n)) :
    AddMonoid.End ((F.obj (.op i)).H n) :=
  (vertex F i n).toAddMonoidHom.comp (d.comp (vertex F i n).symm.toAddMonoidHom)

lemma conj_vertex (F : Jᵒᵖ ⥤ Cx.{0}) (i : J) (n : ℤ) (d x) :
    conj F i n d (vertex F i n x) = vertex F i n (d x) := by
  change vertex F i n (d ((vertex F i n).symm (vertex F i n x))) = _
  rw [AddEquiv.symm_apply_apply]

variable {F G : Jᵒᵖ ⥤ Cx.{0}}

lemma vertex_nat (f : Cx.NatX F G) (i : J) (n : ℤ) (x) :
    vertex G i n (((Cell.single i).cohNat f).H n x) =
      (f.app (.op i)).H n (vertex F i n x) :=
  Cx.square_H_apply (Cell.cohSingleIso_nat _ f i) x

lemma conj_eq (p q : Cx.NatX F G) (i : J) (n : ℤ) (d)
    (h : ∀ x, d (((Cell.single i).cohNat p).H n x) = ((Cell.single i).cohNat q).H n x)
    (x) :
    conj G i n d ((p.app (.op i)).H n x) = (q.app (.op i)).H n x := by
  obtain ⟨x, rfl⟩ := (vertex F i n).surjective x
  rw [← vertex_nat, ← vertex_nat, conj_vertex, h]

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx CxSh.god

lemma graphCoeffs {S : Sites.{0} J} {A B : CDGACoeffs.{0, 0} S} {D : A.JetData B}
    (r : D.Regular) (i : J) (n : ℤ) :
    Roof.Graph (r.good i) (n := n)
      (conj B.cx.Rsections i n (D.conn (Cell.single i) n)) where
  regular := r i
  eq := conj_eq r.good.p.rg r.good.q.rg i n _ (CDGACoeffs.JetData.conn_p r)

end Vertex

abbrev Shape := Discrete Unit
abbrev pt : Shape := Discrete.mk ()
abbrev W := Cell.single pt

end Conn
end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
