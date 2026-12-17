module

public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.Open

variable {G : Type*} [Group G]

@[expose] noncomputable def GLBCore [Finite G] (p k : ℕ) (P : Subgroup G) : Subgroup G :=
  sSup {N | ∃ Q : Subgroup G, Q ≤ P ∧ k ≤ pRank p Q ∧ N = Subgroup.normalizer (Q : Set G)}

@[expose] noncomputable def rankThreeAschCore [Finite G] (k p : ℕ) (P : Subgroup G) : Subgroup G :=
  sSup {N | ∃ X : Subgroup G, X ≤ P ∧ k ≤ pRank p X ∧
    3 ≤ pRank p (X ⊔ (P ⊓ Subgroup.centralizer (X : Set G))) ∧
    N = Subgroup.normalizer (X : Set G)}

end CFSG.Open

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem l114_normalizer_le_glbCore {p : ℕ} {P Q : Subgroup G} (hQ : Q ≤ P)
    (hk : 2 ≤ CFSG.Open.pRank p Q) : Subgroup.normalizer (Q : Set G) ≤ GLBCore p 2 P :=
  le_sSup ⟨Q, hQ, hk, rfl⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.ia_normalizer_le_glbCore {B E : Subgroup G} (hEB : E ≤ B) (h3 : 3 ≤ Open.pRank 3 E) :
    Subgroup.normalizer (E : Set G) ≤ GLBCore 3 3 B :=
  le_sSup ⟨E, hEB, h3, rfl⟩

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1210.normalizer_le_GLBCore' {p k : ℕ} {P Q : Subgroup G} (hQP : Q ≤ P) (hk : k ≤ pRank p Q) :
    Subgroup.normalizer (Q : Set G) ≤ GLBCore p k P :=
  le_sSup ⟨Q, hQP, hk, rfl⟩

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem GLBCore_mono {p k : ℕ} {P P' : Subgroup G} (hPP' : P ≤ P') :
    GLBCore p k P ≤ GLBCore p k P' := by
  unfold GLBCore
  apply sSup_le_sSup
  rintro N ⟨Q, hQP, hk, hN⟩
  exact ⟨Q, hQP.trans hPP', hk, hN⟩

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG.LocalAnalysis.UniqueFourCatalog
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem glbCore_le_of {p k : ℕ} {P X : Subgroup G}
    (h : ∀ Q : Subgroup G, Q ≤ P → k ≤ CFSG.Open.pRank p Q →
      Subgroup.normalizer (Q : Set G) ≤ X) :
    GLBCore p k P ≤ X := by
  unfold GLBCore
  apply sSup_le
  rintro N ⟨Q, hQ, hk, rfl⟩
  exact h Q hQ hk

end CFSG.LocalAnalysis.UniqueFourCatalog

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open scoped MatrixGroups Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem normalizer_le_glbCore {p : ℕ} {Q P : Subgroup G} (hQP : Q ≤ P)
    (hQ : 2 ≤ CFSG.Open.pRank p Q) : Subgroup.normalizer (Q : Set G) ≤ GLBCore p 2 P := by
  unfold GLBCore
  exact le_sSup ⟨Q, hQP, hQ, rfl⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround
