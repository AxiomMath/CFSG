module

public import CFSG.LocalAnalysis.ComponentClassification.AS76bDefs
public import CFSG.Foundations.Basic

public section

namespace CFSG.ComponentClassification.AS76b

open Subgroup CFSG.Open CFSG.ABGLocalTools CFSG.ComponentClassification.AschbacherTightEmbedding

variable {G : Type*} [Group G]

@[expose] def oddCoreIn (Q : Subgroup G) : Subgroup G :=
  (CFSG.Assembly.oddCore Q).map Q.subtype

@[expose] def twoPrimeLayerIn (Q : Subgroup G) : Subgroup G :=
  ((CFSG.layer (Q ⧸ CFSG.Assembly.oddCore Q)).comap
    (QuotientGroup.mk' (CFSG.Assembly.oddCore Q))).map Q.subtype

@[expose] def oUpperTwoPrime (X : Subgroup G) : Subgroup G :=
  closure {x | x ∈ X ∧ ∃ k : ℕ, x ^ (2 ^ k) = 1}

@[expose] def NormalIn (M N : Subgroup G) : Prop :=
  M ≤ N ∧ (M.subgroupOf N).Normal

@[expose] def Asc75Theorem4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (Q : Subgroup G), TightlyEmbedded Q →
    twoPrimeLayerIn Q ≠ oddCoreIn Q →
    NormalIn (twoPrimeLayerIn Q) (twoPrimeLayerIn (⊤ : Subgroup G)) ∨
      (Open.pRank 2 (twoPrimeLayerIn Q) = 1 ∧
        (1 < Open.pRank 2 Q → ∀ g : G, g ∉ normalizer (Q : Set G) →
          Even (Nat.card (rightConjugate Q g ⊓ normalizer (Q : Set G) : Subgroup G)) →
          ∃ S : Subgroup G, IsSylowOf 2 S (rightConjugate Q g) ∧
            S ≤ normalizer (Q : Set G))) ∨
      ∃ g : G, g ∉ normalizer (Q : Set G) ∧ ∃ T : Subgroup G,
        IsSylowOf 2 T (rightConjugate Q g) ∧ T ≤ normalizer (Q : Set G) ∧
        ∃ n : ℕ, 2 ≤ n ∧ ∃ φ : oUpperTwoPrime (Q ⊔ T) →*
            Multiplicative (Fin n → ZMod 2) × Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 n),
          Function.Surjective φ ∧ φ.ker = (oddCoreIn Q).subgroupOf (oUpperTwoPrime (Q ⊔ T))

@[expose] def Asc08Lemma34 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G), Hyp31 A →
    normalClosure (A : Set G) = CFSG.generalizedFitting G ∧
      IsSimpleGroup (CFSG.generalizedFitting G)

end CFSG.ComponentClassification.AS76b

end

namespace CFSG.ComponentClassification.Asc75T4
open Subgroup
open CFSG.ComponentClassification.AS76b
variable {G : Type*} [Group G]

public theorem normalIn_le_normalizer {M X : Subgroup G} (h : NormalIn M X) :
    X ≤ normalizer (M : Set G) :=
  (normal_subgroupOf_iff_le_normalizer h.1).mp h.2

end CFSG.ComponentClassification.Asc75T4

namespace CFSG.ComponentClassification.Asc75T4
open Subgroup
open CFSG.ComponentClassification.AS76b
open scoped MatrixGroups Pointwise commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem oUpperTwoPrime_mono {X Z : Subgroup H} (h : X ≤ Z) :
    oUpperTwoPrime X ≤ oUpperTwoPrime Z :=
  closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

end CFSG.ComponentClassification.Asc75T4

namespace CFSG.ComponentClassification.AS76b
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.AS81.oUpper_le' (X : Subgroup G) : oUpperTwoPrime X ≤ X :=
  (closure_le _).mpr fun _ hx => hx.1

end CFSG.ComponentClassification.AS76b

namespace CFSG.ComponentClassification.AS76b
open Subgroup
variable {G : Type} [Group G]

public theorem mem_oUpperTwoPrime {X : Subgroup G} {x : G} (hx : x ∈ X) {n : ℕ}
    (hn : x ^ 2 ^ n = 1) : x ∈ oUpperTwoPrime X :=
  subset_closure ⟨hx, n, hn⟩

end CFSG.ComponentClassification.AS76b

namespace CFSG.ComponentClassification.AS76b
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.Asc76X.oddCoreIn_le (K : Subgroup G) : oddCoreIn K ≤ K :=
  map_subtype_le _

end CFSG.ComponentClassification.AS76b

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
open CFSG.ComponentClassification.AS76b
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {T : Type} [Group T]

public theorem oUpperTwoPrime_idem (X : Subgroup T) : oUpperTwoPrime (oUpperTwoPrime X) = oUpperTwoPrime X :=
  le_antisymm (Subgroup.closure_mono fun _ hx => ⟨ComponentClassification.AS81.oUpper_le' X hx.1, hx.2⟩)
    ((Subgroup.closure_le _).mpr fun _ hx => Subgroup.subset_closure ⟨Subgroup.subset_closure hx, hx.2⟩)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
