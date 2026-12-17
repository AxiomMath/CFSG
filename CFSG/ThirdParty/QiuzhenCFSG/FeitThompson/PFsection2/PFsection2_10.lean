module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.Basic

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 2: Theorem (2.10)
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section2
universe u

/-! ## (2.10) -/

@[expose] public noncomputable def dadeInclusionExclusionSum {G : Type u}
    [Group G] [Finite G] (L : Subgroup G) (H : G → Subgroup G)
    (reps : Finset (Set G))
    (αB : (B : Set G) → Section1.ClassFunction (MOfSet H L B)) :
    Section1.ClassFunction G :=
  fun g => -(reps.sum fun B =>
    ((-1 : ℂ) ^ Nat.card B) * Section1.inducedCF (MOfSet H L B) (αB B) g)


@[expose] public def dadeInductionFormulaTerm {G : Type u} [Group G] [Finite G]
    (A : Set G) (L : Subgroup G) (H : G → Subgroup G)
    (α : Section1.ClassFunction L) (g a : G) (B : Set G)
    (hAL : ∀ a ∈ A, a ∈ L) (ha : a ∈ A) : ℂ :=
  (α ⟨a, hAL a ha⟩) * (Nat.card (MOfSet H L B) : ℂ)⁻¹ *
    ∑ b : {b : G // b ∈ normalizerIn L B ∧ conjugateInSubgroup L a b},
      (Nat.card (transporterSet g
        (rightTranslateSet (HInter H B : Set G) (b : G))) : ℂ)


end CFSG.Section2

end

namespace CFSG.Section2
universe u

public theorem hypothesis2_of_subset {G : Type u} [Group G] [Finite G]
    {A A1 : Set G} {L : Subgroup G} {H : G → Subgroup G}
    (h : Hypothesis2 A L H) (hsub : A1 ⊆ A)
    (hnorm : L ≤ setNormalizer A1) :
    Hypothesis2 A1 L H where
  subset_punctured a ha := h.subset_punctured a (hsub ha)
  subset_L a ha := h.subset_L a (hsub ha)
  L_le_normalizer := hnorm
  G_conjugate_imp_L_conjugate ha hb hconj :=
    h.G_conjugate_imp_L_conjugate (hsub ha) (hsub hb) hconj
  centralizer_eq_product ha := h.centralizer_eq_product (hsub ha)
  coprime_orders ha hb := h.coprime_orders (hsub ha) (hsub hb)

end CFSG.Section2
