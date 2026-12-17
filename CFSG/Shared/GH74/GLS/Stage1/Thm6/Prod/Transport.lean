module

public import CFSG.GH74.GLS.IVK.Statements.Sec3
public import CFSG.GH74.GLS.Stage2.Local.Defs
import CFSG.GH74.GLS.Stage1.Thm6.Prod.Transport
import CFSG.GroupTheory.Fitting.CharacteristicP

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2011
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage2.Local
open CFSG.GH74.GLS.Stage1.Thm6.Prod
variable {G : Type} [Group G] [Finite G] {z : G} {S : Subgroup G} {q : ℕ} {L₁ : Subgroup (CentralizerBar z)} {L₂ : Subgroup (CentralizerBar z)}

public theorem prodSL2_of_pair (hP : Stage1Pair G z S q L₁ L₂) :
    ∃ (F₁ F₂ : Type) (_ : Field F₁) (_ : Field F₂) (_ : Finite F₁) (_ : Finite F₂),
      Nat.card F₁ = q ∧ Nat.card F₂ = q ∧ IVK.ProdSL2 (CentralizerBar z) L₁ L₂ F₁ F₂ := by
  obtain ⟨F₁, iF₁, fF₁, hF₁q, ⟨e₁⟩⟩ := hP.sl₁
  obtain ⟨F₂, iF₂, fF₂, hF₂q, ⟨e₂⟩⟩ := hP.sl₂
  have hnormal : (L₁ ⊔ L₂).Normal := by
    rw [hP.prod.1]
    exact Stage1.Thm6.Prod.LBar_isNormal z
  have hcent : centralizer ((L₁ ⊔ L₂ : Subgroup (CentralizerBar z)) : Set (CentralizerBar z)) ≤
      L₁ ⊔ L₂ := by
    rw [hP.prod.1, ← hP.fitting]
    exact CFSG.centralizer_generalizedFitting_le _
  exact ⟨F₁, F₂, iF₁, iF₂, fF₁, fF₂, hF₁q, hF₂q,
    ⟨hP.prod.2.1, ⟨e₁⟩, ⟨e₂⟩, hP.prod.2.2, hnormal, hcent⟩⟩

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2011
