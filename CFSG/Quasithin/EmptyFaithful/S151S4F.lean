module

public import CFSG.Quasithin.EmptyFaithful.S151S4B
public import CFSG.Quasithin.EmptyFaithful.S151XF

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank
open scoped commutatorElement

section Statements

variable {G : Type} [Group G] [Finite G]

@[expose] def BaumNormalizesComponentsStatement : Prop :=
  ∀ H T V L : Subgroup G, CharTwo H → IsTwoReducedIn H V → IsSylowTwoOf T H → IsSQTKTC H →
    L ∈ cComp H →
    (∃ (Q : Type) (_ : Group Q) (φ : ↥L →* Q), Function.Surjective φ ∧
      φ.ker = (Subgroup.centralizer (V : Set G)).subgroupOf L ∧ CFSG.IsQuasisimple Q) →
    ¬ ⁅L, thompsonJ T⁆ ≤ Subgroup.centralizer (V : Set G) →
      baum T ≤ Subgroup.normalizer (L : Set G)

end Statements

@[expose] def TheoremC116Three : Prop :=
  ∀ (G : Type) [Group G] [Finite G], BaumNormalizesComponentsStatement (G := G)

namespace S151S4

variable {G : Type} [Group G] [Finite G]

end S151S4

@[expose] def Input15120WreathChar : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T Mc M Z₁ Z₂ V₁ V₂ L : Subgroup G),
    Ctx15120 T Mc M Z₁ Z₂ V₁ V₂ L → CharTwo L → ListA15120 L → ¬ IsBlock2 (L ⊔ s1516 T Z₁) L →
    ¬ s1516 T Z₁ ≤ Subgroup.normalizer (L : Set G) → CharTwo (L ⊔ s1516 T Z₁)

end CFSG.Quasithin
