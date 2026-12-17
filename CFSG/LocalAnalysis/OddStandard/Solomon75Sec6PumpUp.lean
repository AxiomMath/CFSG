module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec6Parts
public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Lemma51
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG CFSG.GH74.GLS CFSG.ComponentClassification.CatalogueBPrimeJoin

open scoped commutatorElement

section Elementary

variable {X : Type} [Group X]

end Elementary

section PumpUp

variable {X : Type} [Group X] [Finite X]

private theorem pumpUp_lPrec {s t : X} {E K M : Subgroup X} {n : ℕ}
    (hs : orderOf s = 2) (ht : orderOf t = 2) (hst : s * t = t * s) (hne : s ≠ t)
    (hKpc : IsPCompIn 2 (cen s) K) (hM : IsPCompIn 2 (cen t) M) (hEK : E ≤ K) (hEM : E ≤ M)
    (hEs : E ≤ cen s) (hEq : IsTwoGenQuasi ↥E) (hEpc : IsPCompIn 2 (cen t ⊓ cen s) E)
    (hEn : IsDoubleCoverOfAlt (↥E ⧸ pPrimeCore 2 ↥E) n)
    (hMn : IsDoubleCoverOfAlt (↥M ⧸ pPrimeCore 2 ↥M) n) : LPrec X M K := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcovEM : E.subgroupOf M ⊔ pPrimeCore 2 ↥M = ⊤ :=
    covers_of_card_le hEM (bc_card_eq hMn hEn).le
  have hMq : IsTwoGenQuasi ↥M :=
    (isTwoGenQuasi_subgroupOf_iff hM.1).1 (isPComponent_two_iff.1 hM.2).2
  have hsM : s ∈ centralizerSection M (pPrimeCoreOf 2 M) :=
    mem_centralizerSection_of_covers hst hM hEM hEs hEq hcovEM
  have hEself : oTwoPrimeOf E = E := oTwoPrimeOf_eq_self_of_primeResidual hEq.1
  have hEEM : E ≤ oTwoPrimeOf (M ⊓ cen s) := by
    have := oTwoPrimeOf_mono (le_inf hEM hEs)
    rwa [hEself] at this
  have hEMM : oTwoPrimeOf (M ⊓ cen s) ≤ M := (oTwoPrimeOf_le _).trans inf_le_left
  have hcovEMM : (oTwoPrimeOf (M ⊓ cen s)).subgroupOf M ⊔ pPrimeCore 2 ↥M = ⊤ := by
    rw [eq_top_iff, ← hcovEM]
    exact sup_le_sup_right (Subgroup.subgroupOf_mono M hEEM) _
  have hEMq : IsTwoGenQuasi ↥(oTwoPrimeOf (M ⊓ cen s)) :=
    isTwoGenQuasi_of_covers hEMM hcovEMM (primeResidual_oTwoPrimeOf _) hMq
  have hEMpc : IsPCompIn 2 (cen t ⊓ cen s) (oTwoPrimeOf (M ⊓ cen s)) :=
    ctl_isPCompIn_oTwoPrimeOf (inf_le_inf_right _ hM.1)
      (cn_isSubnormal_inf inf_le_left inf_le_right (isPComponent_two_iff.1 hM.2).1) hEMq
  have heq : E = oTwoPrimeOf (M ⊓ cen s) := eq_of_isPCompIn_of_le hEpc hEMpc le_rfl hEEM hEq
  have hlt : lTwist M s ≤ K := lTwist_le_of_isPCompIn hKpc (heq ▸ hEK)
  exact Or.inr ⟨t, s, ht, hs, hst.symm, hne.symm, hM, hKpc, hsM, hlt⟩

end PumpUp

theorem sec6PumpUpHolds : Sec6PumpUpHolds := by
  intro X _ _ n hX _ h51 s t u K M hs ht hst hne hK hKn hM htK hlt
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup X := hX.simple
  set E : Subgroup X := oTwoPrimeOf (K ⊓ cen t) with hEdef
  have hKs : K ≤ cen s := hK.2.2.1.1
  have hKq : IsTwoGenQuasi ↥K :=
    (isTwoGenQuasi_subgroupOf_iff hKs).1 (isPComponent_two_iff.1 hK.2.2.1.2).2
  have ht2 : t ^ 2 = 1 := by
    have := pow_orderOf_eq_one t
    rwa [ht] at this
  have hEK : E ≤ K := (oTwoPrimeOf_le _).trans inf_le_left
  have hEs : E ≤ cen s := hEK.trans hKs
  have hEM : E ≤ M := by
    have h1 : E ≤ lTwist K t := by
      rw [lTwist, oPrimeResidualOf_two_eq_oTwoPrimeOf]
      exact oTwoPrimeOf_mono le_sup_left
    exact h1.trans hlt
  have hcovE : E.subgroupOf K ⊔ pPrimeCore 2 ↥K = ⊤ :=
    oTwoPrimeOf_inf_centralizer_covers ht2 hKq.1 htK
  have hEq : IsTwoGenQuasi ↥E :=
    isTwoGenQuasi_of_covers hEK hcovE (primeResidual_oTwoPrimeOf _) hKq
  have hEn : IsDoubleCoverOfAlt (↥E ⧸ pPrimeCore 2 ↥E) n :=
    (isDoubleCoverOfAlt_quot_iff_of_covers hEK hcovE n).2 hKn
  have hEpc : IsPCompIn 2 (cen t ⊓ cen s) E :=
    ctl_isPCompIn_oTwoPrimeOf (le_inf inf_le_right (inf_le_left.trans hKs))
      (cn_isSubnormal_inf inf_le_right inf_le_left (isPComponent_two_iff.1 hK.2.2.1.2).1)
      hEq
  obtain ⟨v, hv⟩ := ctl_twist hK hcovE hEpc
  have hE1 : E ≤ Sec6K X n (cen t ⊓ cen s) := le_sSup (Or.inl ⟨⟨v, hv⟩, hEn⟩)
  have hsCt : s ∈ cen t := Subgroup.mem_centralizer_singleton_iff.2 hst
  have hCt : cen t ≠ ⊤ := centralizer_ne_top_of_simple hX.nonabelian ht
  have hE2 : E ≤ Sec6K X n (cen t) := hE1.trans (h51.b (cen t) hCt s hsCt hs).1
  have hMK : Sec6KComp X n (cen t) M := by
    refine ctl_mem_of_le_sSup (S := {L | Sec6KComp X n (cen t) L}) hM ?_ hEM hE2 hEq
    rintro J (⟨⟨w, hw⟩, -⟩ | ⟨hJ, -⟩)
    · exact hw.2.2.1
    · exact hJ.1
  rcases hMK with ⟨⟨w, hw⟩, hMn⟩ | hMc
  · exact Or.inl ⟨⟨w, hw⟩, hMn,
      pumpUp_lPrec hs ht hst hne hK.2.2.1 hM hEK hEM hEs hEq hEpc hEn hMn⟩
  · exact Or.inr hMc

end CFSG.OddStandard.Solomon75
