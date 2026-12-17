module

public import CFSG.Quasithin.Background.A3ComponentsQuotient
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Quasithin.Background.GoldschmidtS146RPair

namespace CFSG.Quasithin.SzPS8
open CFSG.Open
open CFSG.Quasithin.GoldS146R
open scoped commutatorElement

public theorem exists_cComp_map_eq {Hg Γ : Type} [Group Hg] [Finite Hg] [Group Γ]
    (hspan : cCompSpan (⊤ : Subgroup Hg) = perfectCore (⊤ : Subgroup Hg))
    (ρ : Hg →* Γ) (hρ : Function.Surjective ρ)
    {K : Subgroup Γ} (hKn : K.Normal) (hKs : IsSimpleGroup ↥K) (hKnc : ¬ IsMulCommutative ↥K) :
    ∃ L ∈ cComp (⊤ : Subgroup Hg), L.map ρ = K := by
  classical
  have : Finite Γ := Finite.of_surjective ρ hρ
  by_contra hcon
  push Not at hcon
  set X : Subgroup Hg := K.comap ρ with hX
  have hXK : X.map ρ = K := Subgroup.map_comap_eq_self_of_surjective hρ K
  have hKperf : ⁅K, K⁆ = K := commutator_self_of_simple hKs hKnc
  have key : ∀ L ∈ cComp (⊤ : Subgroup Hg), L.map ρ ≤ Subgroup.centralizer (K : Set Γ) := by
    intro L hL
    set A : Subgroup Γ := L.map ρ with hA
    have hcomm : (⁅L, X⁆).map ρ = ⁅A, K⁆ := by rw [Subgroup.map_commutator, hXK]
    have hAK_le : ⁅A, K⁆ ≤ K := Subgroup.commutator_le_right A K
    have hKnormAK : K ≤ Subgroup.normalizer ((⁅A, K⁆ : Subgroup Γ) : Set Γ) :=
      le_sup_right.trans (ProperTwoGeneratedCore.LocalCriterionProperHull.properHull_commutator_normalized A K)
    have hnorm : (⁅A, K⁆.subgroupOf K).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hAK_le).mpr hKnormAK
    have hAsub : IsSubnormal A ⊤ := A3.subnormal_top_map hρ (subnormal_of_mem_cComp hL)
    rcases hKs.eq_bot_or_eq_top_of_normal (⁅A, K⁆.subgroupOf K) with h0 | h1
    · have hbot : ⁅A, K⁆ = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have : (⟨x, hAK_le hx⟩ : ↥K) ∈ ⁅A, K⁆.subgroupOf K := hx
        rw [h0, Subgroup.mem_bot] at this
        simpa using congrArg Subtype.val this
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot
    · have hAKeq : ⁅A, K⁆ = K := by
        have := Subgroup.subgroupOf_eq_top.mp h1
        exact le_antisymm hAK_le this
      rcases cComp_commutator_dichotomy hL X with ⟨-, hsolv⟩ | hconj
      · exfalso
        have hs : Group.IsSolvable ↥K := by
          have hs' : Group.IsSolvable ↥((⁅L, X⁆).map ρ) :=
            haveI := hsolv
            Group.isSolvable_of_surjective (f := ρ.subgroupMap (⁅L, X⁆))
              (ρ.subgroupMap_surjective _)
          rw [hcomm, hAKeq] at hs'
          exact hs'
        exact hKnc ⟨⟨fun a b => (IsSimpleGroup.comm_iff_isSolvable.mpr hs) a b⟩⟩
      · have hAle : A ≤ K := by
          calc A ≤ conjClosure A K := by
                intro a ha
                exact Subgroup.subset_closure ⟨1, K.one_mem, a, ha, by simp⟩
            _ = ⁅A, K⁆ := by
                have := congrArg (Subgroup.map ρ) hconj
                rw [hcomm, A3.map_conjClosure, hXK] at this
                exact this.symm
            _ = K := hAKeq
        have hAsubK : IsSubnormal A K := A3.subnormal_of_le_of_le hAsub hAle le_top
        by_cases hAbot : A = ⊥
        · rw [hAbot]; exact bot_le
        · exfalso
          have : A = K := eq_of_isSubnormal_of_simple (A := K) hAsubK hAbot
          exact hcon L hL this
  have hall : K ≤ Subgroup.centralizer (K : Set Γ) := by
    have h1 : K ≤ perfectCore (⊤ : Subgroup Γ) := le_perfectCore_of_perfect le_top hKperf
    have h2 : (perfectCore (⊤ : Subgroup Hg)).map ρ = perfectCore (⊤ : Subgroup Γ) := by
      rw [map_perfectCore, Subgroup.map_top_of_surjective ρ hρ]
    rw [← h2, ← hspan] at h1
    unfold cCompSpan at h1
    rw [(Subgroup.gc_map_comap ρ).l_sSup] at h1
    exact h1.trans (iSup₂_le fun L hL => key L hL)
  refine hKnc ⟨⟨fun a b => ?_⟩⟩
  have := Subgroup.mem_centralizer_iff.mp (hall a.2) b b.2
  exact Subtype.ext this.symm

end CFSG.Quasithin.SzPS8
