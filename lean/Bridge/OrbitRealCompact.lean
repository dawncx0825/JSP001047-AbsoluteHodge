module
public import Bridge.OrbitRealPad
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension

/-! Producing the front and all horizontal tests from the smooth
connected affine before the last multiplicative factor. -/
@[expose] public noncomputable section
set_option maxHeartbeats 550000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set SFT
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz

variable [Resolution] (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X]
  [PathConnectedSpace (A.pt ratCx)] {d : ℕ}

theorem compact (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ F : Front d, Nonempty (F.A ≅ A) := by
  obtain ⟨M,hp,h⟩ := Resolution.compactifyAffine A.π inferInstance
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let X : SchFT ℚ := ⟨M.Y,M.π⟩
  let e : A ≅ X.openSub M.j.opensRange :=
    isoMk M.j.isoOpensRange ((M.j.isoOpensRange_hom_ι_assoc M.π).trans M.over)
  refine ⟨{ X := X
            U := M.j.opensRange
            W := M.j.opensRange
            n := M.n
            D := M.V
            isB := Finset.univ
            projective := hp
            snc := M.snc
            dim := M.rdim_eq dim
            pos := hd
            memU := ?_
            memW := M.range
            hyperplane := h
            affine := IsAffine.of_isIso e.inv.hom
            connected := ?_ }, ⟨e.symm⟩⟩
  · intro x
    simpa using M.range x
  · exact (e.hom.pt_bijective (s := ratCx)).surjective.pathConnectedSpace (e.hom.an ratCx).continuous

theorem trials (wl : Boundary) (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ F : Front d, Nonempty (F.A ≅ A) ∧
      Nonempty (Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d) := by
  obtain ⟨F,e⟩ := compact A hd dim
  exact ⟨F,e,F.tests wl⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
