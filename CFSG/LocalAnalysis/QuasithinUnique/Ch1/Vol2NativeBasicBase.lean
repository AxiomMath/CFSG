
module

public import CFSG.Quasithin.Vol2.Ch1Comm

@[expose] public section

namespace CFSG.QuasithinUnique.Vol2Native

open CFSG.Open
open CFSG.Quasithin hiding lemma_1_2_1_one lemma_1_2_1_two lemma_1_2_4_exists lemma_1_2_4_unique
  lemma_1_2_4_existsUnique normal_conjClosure_of_pCoreOf_ne_bot

structure SQTKHypCat (G : Type) [Group G] : Prop where
  finite : Finite G
  sqt : CFSG.IsStronglyQuasithin G
  kgroup : CFSG.SectionRank.IsKGroupCat G
  o2 : CFSG.pCore 2 G = ⊥

abbrev A23ListCat (S : Type) [Group S] : Prop := CFSG.Milestones.SQTKSimpleList S

def A36ConclusionCat {G : Type} [Group G] (L : Subgroup G) : Prop :=
  (CFSG.IsComponent L ∧ IsSimpleGroup ↥L ∧ A23ListCat ↥L) ∨
    (CFSG.IsComponent L ∧ Nat.card (Subgroup.center ↥L) = 3 ∧ A36Case2List ↥L) ∨
    A36Case3 ↥L ∨ A36Case4 ↥L

def A36StrongCat {G : Type} [Group G] (L : Subgroup G) : Prop :=
  A36ConclusionCat L ∧ A36Common ↥L ∧ ((A36Case3 ↥L ∨ A36Case4 ↥L) → A36Extra ↥L)

def A36StatementCat (G : Type) [Group G] : Prop :=
  ∀ L ∈ cComp (⊤ : Subgroup G), A36StrongCat L

def A36ForSQTKCat : Prop := ∀ (Q : Type) [Group Q], SQTKHypCat Q → A36StatementCat Q

def A36CoreCat {G : Type} [Group G] (L : Subgroup G) : Prop :=
  (CFSG.IsComponent L ∨ A36Case3 ↥L ∨ A36Case4 ↥L) ∧ A36Common ↥L ∧
    ((A36Case3 ↥L ∨ A36Case4 ↥L) → A36Extra ↥L)

def A36CoreStatementCat (G : Type) [Group G] : Prop :=
  ∀ L ∈ cComp (⊤ : Subgroup G), A36CoreCat L

def A36CoreForSQTKCat : Prop :=
  ∀ (Q : Type) [Group Q], SQTKHypCat Q → A36CoreStatementCat Q

theorem A36StrongCat.core {G : Type} [Group G] {L : Subgroup G} (h : A36StrongCat L) :
    A36CoreCat L := by
  refine ⟨?_, h.2.1, h.2.2⟩
  rcases h.1 with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ | h3 | h4
  · exact Or.inl hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

theorem A36ForSQTKCat.core (h : A36ForSQTKCat) : A36CoreForSQTKCat := fun Q _ hQ L hL =>
  (h Q hQ L hL).core

def A37ForSQTKCat : Prop := ∀ (Q : Type) [Group Q], SQTKHypCat Q → A37Statement Q

def A38ForSQTKCat : Prop := ∀ (Q : Type) [Group Q], SQTKHypCat Q → A38Part3 Q

def A39ForSQTKCat : Prop := ∀ (Q : Type) [Group Q], SQTKHypCat Q → A39Statement Q

def A312ForSQTKCat : Prop := ∀ (Q : Type) [Group Q], SQTKHypCat Q → A312Statement Q

theorem SQTKHypCat.quotient_pCore (X : Type) [Group X] [Finite X]
    (hX : CFSG.SectionRank.IsSQTKCat X) : SQTKHypCat (X ⧸ CFSG.pCore 2 X) where
  finite := inferInstance
  sqt := (CFSG.SectionRank.isStronglyQuasithin_quotient_two_group_iff (CFSG.pCore 2 X)
    CFSG.pCore_isPGroup).2 hX.1
  kgroup := hX.2.quotient _
  o2 := pCore_two_quotient_pCore_two X

section Ambient

variable {G : Type} [Group G] [Finite G]

theorem sqtkHypCat_quotient_of_pCoreOf_ne_bot (hK : LocalSQTK G) {H : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) : SQTKHypCat (↥H ⧸ CFSG.pCore 2 ↥H) :=
  SQTKHypCat.quotient_pCore ↥H (hK H hH)

theorem lemma_1_2_1_one (hK : LocalSQTK G) (h39 : A39ForSQTKCat) {H : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) : cCompSpan H = perfectCore H :=
  cCompSpan_eq_perfectCore_of_subgroup H
    (h39 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH)).1

theorem lemma_1_2_1_two (hK : LocalSQTK G) (h37 : A37ForSQTKCat) {H L₁ L₂ : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) (h₁ : L₁ ∈ cComp H) (h₂ : L₂ ∈ cComp H) (hne : L₁ ≠ L₂) :
    ⁅L₁, L₂⁆ ≤ pCoreOf 2 L₁ ⊓ pCoreOf 2 L₂ ∧ pCoreOf 2 L₁ ⊓ pCoreOf 2 L₂ ≤ pCoreOf 2 H :=
  Quasithin.commutator_le_pCoreOf_inf_of_le_sq h₁ h₂
    (commutator_le_pCoreOf_of_ne
      (h37 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH)) h₁ h₂ hne)

theorem lemma_1_2_1_four (hK : LocalSQTK G) (h36 : A36ForSQTKCat) {H L : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) (hL : L ∈ cComp H) : A36ConclusionCat (modO2Image H L) :=
  (h36 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH) _ (modO2Image_mem_cComp hL)).1

theorem lemma_1_2_1_four_core (hK : LocalSQTK G) (h36 : A36CoreForSQTKCat) {H L : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) (hL : L ∈ cComp H) : A36CoreCat (modO2Image H L) :=
  h36 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH) _ (modO2Image_mem_cComp hL)

theorem lemma_1_2_1_four_strong (hK : LocalSQTK G) (h36 : A36ForSQTKCat) {H L : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) (hL : L ∈ cComp H) : A36StrongCat (modO2Image H L) :=
  h36 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH) _ (modO2Image_mem_cComp hL)

theorem lemma_1_2_4_exists (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h39 : A39ForSQTKCat)
    {H S B : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H) (hBH : B ≤ H)
    (hB : B ∈ lFamily S) : ∃ L ∈ cComp H, B ≤ L :=
  have hQ := sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH
  exists_cComp_ge_of_subgroup hS hBH hB (h37 _ hQ) (h39 _ hQ)

theorem lemma_1_2_4_unique (hK : LocalSQTK G) (h37 : A37ForSQTKCat) {H S B L₁ L₂ : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) (hB : B ∈ lFamily S) (h₁ : L₁ ∈ cComp H) (h₂ : L₂ ∈ cComp H)
    (hB₁ : B ≤ L₁) (hB₂ : B ≤ L₂) : L₁ = L₂ :=
  CFSG.Quasithin.lemma_1_2_4_unique (h37 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH)) hB h₁ h₂
    hB₁ hB₂

theorem lemma_1_2_4_existsUnique (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h39 : A39ForSQTKCat)
    {H S B : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H) (hBH : B ≤ H)
    (hB : B ∈ lFamily S) : ∃! L, L ∈ cComp H ∧ B ≤ L := by
  obtain ⟨L, hL, hBL⟩ := lemma_1_2_4_exists hK h37 h39 hH hS hBH hB
  exact ⟨L, ⟨hL, hBL⟩, fun L' hL' => lemma_1_2_4_unique hK h37 hH hB hL'.1 hL hL'.2 hBL⟩

theorem normal_conjClosure_of_pCoreOf_ne_bot (hK : LocalSQTK G) (h37 : A37ForSQTKCat)
    (h38 : A38ForSQTKCat) {H T L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hT : IsSylowTwoOf T H)
    (hL : L ∈ cComp H) : H ≤ Subgroup.normalizer (conjClosure L T : Set G) :=
  have hQ := sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH
  normal_conjClosure_of_subgroup hT hL (h37 _ hQ) (h38 _ hQ)

end Ambient

end CFSG.QuasithinUnique.Vol2Native
