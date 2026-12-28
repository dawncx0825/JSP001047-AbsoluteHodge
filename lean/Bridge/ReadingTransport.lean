module
public import Bridge.ReadingInverse
public import Bridge.ReadingSupport
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.Separated
/-! Transport compact supports and relative periods to the original
complex fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence Geo Analytic Form Betti SFT
open Disk.Shore.Compact
set_option maxHeartbeats 1600000
variable {S T : Scheme.{0}} {u : T ⟶ S} {s : S.pt ℂ} {t : T.pt ℂ}
    {D X : SFT S} {D' X' : SFT T}
    {b : D ⟶ X} {b' : D' ⟶ X'}
    {cd : Cart u D' D} {cx : Cart u X' X}
    (hc : cd.Comm cx b' b) (e : u.pt t = s)

def returnMap (c : Cart u X' X) (a : u.pt t = s) : C(X.pt s,X'.pt t) :=
  ⟨(c.pb.anHomeomorph a).symm,(c.pb.anHomeomorph a).symm.continuous⟩

theorem return_hol (c : Cart u X' X) (a : u.pt t = s) (x) : HolAt (returnMap c a) x :=
  c.pb.regAt_anHomeomorph_symm a x

theorem return_left (c : Cart u X' X) (a : u.pt t = s) :
    (returnMap c a).comp (c.an a) = .id _ :=
  ContinuousMap.ext fun z => (c.pb.anHomeomorph a).symm_apply_apply z

theorem return_right (c : Cart u X' X) (a : u.pt t = s) :
    (c.an a).comp (returnMap c a) = .id _ :=
  ContinuousMap.ext fun z => (c.pb.anHomeomorph a).apply_symm_apply z

section
include hc
theorem transport_range : range ((cx.an e).comp (b'.an t)) = range (b.an s) := by
  rw [hc.an e]
  ext z
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨cd.an e y,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := (cd.ptHomeo e).surjective y
    exact ⟨v,rfl⟩

theorem transport_emb [IsClosedImmersion b.hom] :
    IsEmbedding ((cx.an e).comp (b'.an t)) := by
  rw [hc.an e]
  exact (b.isEmbedding_an s).comp (cd.ptHomeo e).isEmbedding

theorem transport_smooth (x) : SmoothAt ((cx.an e).comp (b'.an t)) x := by
  rw [hc.an e]
  exact (smoothAtAn s b _).comp (cd.pb.regAt_anHomeomorph e x)
end

theorem return_support {k : Set (X'.pt t)} {a : Form (X'.pt t)} (ha : a.SupportedIn k) :
    (pullGlobal (returnMap cx e) (fun z => (return_hol cx e z).smoothAt) a).SupportedIn
      ((cx.an e) '' k) := by
  intro z hz
  exact pull_global_zero _ (ha _ (fun h => hz ⟨_,h,DFunLike.congr_fun (return_right cx e) z⟩))

#print axioms return_hol
#print axioms transport_range
#print axioms transport_emb
#print axioms transport_smooth
#print axioms return_support
end AbsoluteHodge.Bridge.Affine.Reading
