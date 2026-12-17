module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.EvenBN.G2.LocalYTwentyEight

public section

namespace CFSG.LocalAnalysis.EvenBN.G2

open Subgroup CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.ComponentClassification.UnbalancedCatalog CFSG.ComponentClassification.RankTwoExceptional
open CFSG.LocalAnalysis.EvenBN.Common (CosetData)
open scoped commutatorElement Pointwise

section Defs

variable
  {G : Type*} [Group G] {L : Subgroup G} {K : Type} [Field K] [CharP K 2]

@[expose] noncomputable def yamadaC₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaR₅ d t ⊓ yamadaCstar d t

@[expose] noncomputable def yamadaL₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaL₃ d t ⊔ yamadaL₄ d t

@[expose] noncomputable def yamadaE₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaL₅ d t ⊓ yamadaC₅ d t

@[expose] noncomputable def yamadaS₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaS₃ d t ⊔ yamadaS₄ d t

@[expose] noncomputable def yamadaM₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaM₃ d t ⊔ yamadaM₄ d t

@[expose] noncomputable def yamadaD₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaD₃ d t ⊔ yamadaD₄ d t

@[expose] noncomputable def yamadaF₅ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaF₃ d t ⊔ yamadaF₄ d t

@[expose] noncomputable def yamadaL₆ (d : G2Data L K) (t : G) : Subgroup G :=
  pCoreOf 2 (normalizer (yamadaL₂ d t : Set G))

@[expose] noncomputable def yamadaR₆ (d : G2Data L K) (t : G) : Subgroup G :=
  yamadaL₆ d t ⊔ d.S

theorem yamadaL₆_le (d : G2Data L K) (t : G) :
    yamadaL₆ d t ≤ normalizer (yamadaL₂ d t : Set G) :=
  LieType.BorelTits.pCoreOf_le 2 _

theorem le_normalizer_yamadaL₆ (d : G2Data L K) (t : G) :
    normalizer (yamadaL₂ d t : Set G) ≤ normalizer (yamadaL₆ d t : Set G) :=
  LieType.BorelTits.le_normalizer_pCoreOf 2 _

end Defs

end CFSG.LocalAnalysis.EvenBN.G2

end

namespace CFSG.LocalAnalysis.EvenBN.G2.Setup
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {t : G} {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem isPGroup_yamadaL₆ (d : G2Data L K) (t : G) : IsPGroup 2 (yamadaL₆ d t) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  LieType.BorelTits.pCoreOf_isPGroup 2 _

end CFSG.LocalAnalysis.EvenBN.G2.Setup

namespace CFSG.LocalAnalysis.EvenBN.G2.Setup
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {f : ℕ} {t : G} {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem S_le_normalizer_yamadaL₆ (h : Setup G L f t) (d : G2Data L K) :
    d.S ≤ normalizer (yamadaL₆ d t : Set G) :=
  (h.S_le_normalizer_yamadaL₂ d).trans (le_normalizer_yamadaL₆ d t)

end CFSG.LocalAnalysis.EvenBN.G2.Setup

namespace CFSG.LocalAnalysis.EvenBN.G2.Setup
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {f : ℕ} {t : G} {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem yamadaR₆_le_normalizer_yamadaL₂ (h : Setup G L f t) (d : G2Data L K) :
    yamadaR₆ d t ≤ normalizer (yamadaL₂ d t : Set G) :=
  sup_le (yamadaL₆_le d t) (h.S_le_normalizer_yamadaL₂ d)

end CFSG.LocalAnalysis.EvenBN.G2.Setup
