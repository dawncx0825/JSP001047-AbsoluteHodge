module
public import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundaryProof
public import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
public import OAI.NumberTheory.Transcendence.Geo.PD.SNC
public import OAI.NumberTheory.Transcendence.Geo.PD.RelVanishing
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations

/-! Borderline injectivity under deletion of one SNC component.
Adapted from WLBoundaryProof.delete and ThomPair.rel_zero_open,
keeping the injective half of the double relative sequence. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti WeakLefschetz

variable {S : Scheme.{0}} {X Y D E U V : SFT S} {s : S.pt ℂ} {n : ℤ}

theorem thom_inj [Purity] [AnRegular]
    {i : D ⟶ X} {j : U ⟶ X} {k : E ⟶ Y} {l : V ⟶ Y}
    (h : ThomPair i j 1) (h' : ThomPair k l 1)
    {f : X ⟶ Y} {g : D ⟶ E} {p : U ⟶ V}
    (sq : IsPullback i g f k) (wp : j ≫ f = p ≫ l)
    (hg : Subsingleton (relCohom ℚ (g.an s) (n-1))) :
    Function.Injective (relPullH ℚ _ _ _ _ (an_comm s wp).symm (n+1)) := by
  obtain ⟨surj,inj⟩ := (relCohom_zero_iff (show (n-2)+1 = _ by omega)).mp hg
  have e : n-2 + 2*(↑(1:ℕ):ℤ) = n := by omega
  have e' : n-1 + 2*(↑(1:ℕ):ℤ) = n+1 := by omega
  have a : Function.Surjective (relPullH ℚ _ _ _ _ (an_comm s wp) n) := by
    intro x
    obtain ⟨y,rfl⟩ := (h.thom s ℚ e).surjective x
    obtain ⟨z,rfl⟩ := surj y
    exact ⟨_, h.relPullH_thom h' s sq wp e z⟩
  have b : Function.Injective (relPullH ℚ _ _ _ _ (an_comm s wp) (n+1)) := by
    intro x y
    obtain ⟨x,rfl⟩ := (h'.thom s ℚ e').surjective x
    obtain ⟨y,rfl⟩ := (h'.thom s ℚ e').surjective y
    rw [h.relPullH_thom h' s sq wp, h.relPullH_thom h' s sq wp]
    intro hxy
    rw [inj ((h.thom s ℚ e').injective hxy)]
  exact ((relPullH_mate _ rfl).mp ⟨a,b⟩).2

def Injects (s : S.pt ℂ) (n : ℤ) (I : X.X.IdealSheafData) (u : U ⟶ X) :=
  Function.Injective (relPullH ℚ _ _ _ _
    (an_comm s (u.closedSub_imm _ I le_rfl).symm) (n+1))

theorem delete [Purity] [AnRegular] {ι : Type} {D : ι → X.X.IdealSheafData}
    (h : X.π.SNC D) {i j : ι} (hne : j ≠ i)
    {u : U ⟶ X} (p : TruePair (X.closedImm (D j)) u)
    (hv : ZeroAt s ℚ (n-1) (X.closedSub (D j))
      ((D i).comap (X.closedImm (D j)).hom)) :
    Injects s n (D i) u := by
  have sq := (X.closedImm (D j)).isPullback_closedSub (D i)
  have tq := u.isPullback_closedSub (D i)
  have a := (p.of_pullback sq tq).thomPair_label (snc_closedSub h i) ⟨j,hne⟩ (by
    rw [ker_of_closed_pullback sq, ker_closedImm])
  have b := p.thomPair_label h j (X.ker_closedImm _)
  exact thom_inj a b (isPullback_of_hom sq) (isPullback_of_hom tq).w hv

end AbsoluteHodge.Bridge.Disk.Ambient
