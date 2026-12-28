module
public import Bridge.Concrete
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-! Recover continuous local actions from the integral representations
of the measured systems. The unit supplies the line needed to remove
the common twist. -/
public section
namespace AbsoluteHodge.Bridge
open Matrix OAI.NumberTheory.Transcendence
open Groups MumfordTate

theorem etale_of_realizes {T F : Type} [Fintype T] [DecidableEq T]
    [Fintype F] [DecidableEq F] {X : Sys ⊥ T} {C : L.Core T F}
    {ρ : GQ →* GL T ZHat} (hr : M.Realizes X C ρ) : X.Etale := by
  have hi : Integralizable (fun v : Nat.Primes × GK ⊥ => X.rho v.1 v.2) :=
    .of_realize (ρ.comp (GK ⊥).subtype) (hr.continuous.comp continuous_subtype_val) hr.rho
  exact RSys.Etale.of_matrix hi.one hi.mul hi.local_matrix

theorem etale_of_measurement {geo : GeoPred} {t : Sys ⊥ Unit} {extra : M.Append}
    (hu : geo ⊥ (RSys.unit ⊥ (RI ⊥))) (hm : M.Measures geo t extra) :
    AllRat geo (fun _ _ _ X => X.Etale) := by
  intro n _ _ X hx
  obtain ⟨d, ⟨_,_,_,_,_,_,_,_,_,_,hr,_,hs⟩, ⟨_,_,_,_,_,_,_,_,_,_,hr',_,hs'⟩⟩ :=
    ((hm two X hx).and (hm two (RSys.unit ⊥ (RI ⊥)) hu)).exists
  have hX := (etale_of_realizes hr).subquotient hs
  have ht := (etale_of_realizes hr').subquotient hs'
  rw [RSys.tateTwist, RSys.unit_lineTwist] at ht
  have h := hX.lineTwist ht.dual
  rwa [RSys.tateTwist, RSys.lineTwist_lineTwist_dual] at h

theorem etale_of_measures (pp : Deep.PP)
    (hm : M.Measures (Geometric pp) tateSys B.BAppend) :
    AllRat (Geometric pp) (fun _ _ _ X => X.Etale) :=
  etale_of_measurement ((geoClosed_geometric pp).tens ⊥).unit hm

end AbsoluteHodge.Bridge
