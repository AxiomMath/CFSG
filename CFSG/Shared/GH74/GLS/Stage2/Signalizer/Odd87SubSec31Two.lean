module

public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87L31Stmt
import CFSG.GH74.GLS.Stage2.Signalizer.Odd87SubSec31Two

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage12
open CFSG.GH74.GLS.Stage2.Local
open CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem comps_le_two (hL : Lemma31Narrow) {z : G} {k : Kind} {S : Subgroup G}
    (hctx : Stage2Ctx G z k S) {H : Subgroup G} (hH : H ≠ ⊤) (hz : z ∈ H)
    {K₁ K₂ K₃ : Subgroup ↥H} (h₁ : IsComponent K₁) (h₂ : IsComponent K₂) (h₃ : IsComponent K₃) :
    K₁ = K₂ ∨ K₁ = K₃ ∨ K₂ = K₃ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h12, h13, h23⟩ := hcon
  have hB : SecOfG G z ↥H (⟨z, hz⟩ : ↥H) :=
    ⟨H, ⊥, inferInstance, hz, hH, by simp, QuotientGroup.quotientBot, rfl⟩
  exact sec31_two hL hctx hB h₁ h₂ h₃ h12 h13 h23

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182
