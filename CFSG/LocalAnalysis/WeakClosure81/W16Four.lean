module

public import CFSG.LocalAnalysis.WeakClosure81.W16Inputs
public import CFSG.LocalAnalysis.WeakClosure81.W16Three
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

namespace Cex16

variable {M V₀ V U S : Subgroup G}

theorem wClos_le_centralizer (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S) :
    E3.wClos V 0 S ≤ centralizer (V : Set G) :=
  (E3.wClos_mono h.sylow.le).trans (h1 hS h.hyp h.mbar h.le h.n_lt_mBar)

theorem uniqueMax_normalizer_wClos (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S) :
    UniqueMax M (M ⊓ normalizer (E3.wClos V 0 S : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH := h.hyp
  set Q : Subgroup G := S ⊓ (M ⊓ centralizer (V : Set G)) with hQ
  have hNH : M ⊓ centralizer (V : Set G) ≤ M ⊓ centralizer (U : Set G) :=
    inf_le_inf_left M (Subgroup.centralizer_le h.le)
  have hnormal : ((M ⊓ centralizer (V : Set G)).subgroupOf
      (M ⊓ centralizer (U : Set G))).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hNH]
    intro x hx
    have hxV : x ∈ normalizer (V : Set G) := by rw [hH.h6.normalizer_eq]; exact hx.1
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨Subgroup.le_normalizer hx.1, CFSG.mem_normalizer_centralizer_of_mem_normalizer hxV⟩
  have hSyl : IsSylowIn 2 Q (M ⊓ centralizer (V : Set G)) := h.sylow.inf_normal hNH hnormal
  have hWQ : E3.wClos V 0 S ≤ Q :=
    le_inf (E3.wClos_le 0 S) (le_inf ((E3.wClos_le 0 S).trans h.S_le_M)
      (h.wClos_le_centralizer h1 hS))
  have heq : E3.wClos V 0 S = E3.wClos V 0 Q :=
    le_antisymm (E3.wClos_le_of_forall fun A hA => E3.le_wClos ⟨(E3.le_wClos hA).trans hWQ, hA.2⟩)
      (E3.wClos_mono (inf_le_left : Q ≤ S))
  have hNQ : normalizer (Q : Set G) ≤ normalizer (E3.wClos V 0 S : Set G) := by
    rw [heq]
    exact E3.normalizer_le_normalizer_wClos Q
  exact InCalU.mono hH.isMax (hH.qclause Q hSyl) (inf_le_inf_left M hNQ) inf_le_left

omit [Finite G] in
theorem V_le_wClos (h : Cex16 M V₀ V U S) : V ≤ E3.wClos V 0 S :=
  E3.le_wClos ⟨h.V_le_S, 1, by rw [conjSubgroup_one], by
    rw [conjSubgroup_one]; exact E3.mQuot_self V⟩

omit [Finite G] in
theorem wClos_ne_bot (h : Cex16 M V₀ V U S) : E3.wClos V 0 S ≠ ⊥ := by
  intro hb
  have hle : V₀ ≤ E3.wClos V 0 S := h.hyp.h6.le.trans h.V_le_wClos
  rw [hb] at hle
  exact h.hyp.ne_bot (le_bot_iff.1 hle)

theorem normalizer_wClos_le (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S) :
    normalizer (E3.wClos V 0 S : Set G) ≤ M :=
  normalizer_le_of_inCalU (h.uniqueMax_normalizer_wClos h1 hS) inf_le_right h.wClos_ne_bot
    (h.sylow.isPGroup.to_le (E3.wClos_le 0 S))

theorem isSylowIn_centralizer (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S) :
    IsSylowIn 2 S (centralizer (U : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP, hSP⟩ := exists_isSylowIn_ge 2 h.S_le_centralizer h.sylow.isPGroup
  have hPS : P ≤ S := by
    by_contra hne
    obtain ⟨x, hxP, hxS, hxN⟩ := exists_mem_normalizer_of_lt hP.isPGroup
      (lt_of_le_of_ne hSP fun he => hne (he ▸ le_rfl))
    have hxM : x ∈ M := h.normalizer_wClos_le h1 hS (E3.normalizer_le_normalizer_wClos S hxN)
    have hxH : x ∈ M ⊓ centralizer (U : Set G) := ⟨hxM, hP.le hxP⟩
    have hT2 : IsPGroup 2 ↥(S ⊔ zpowers x) :=
      hP.isPGroup.to_le (sup_le hSP (zpowers_le.2 hxP))
    have hTH : S ⊔ zpowers x ≤ M ⊓ centralizer (U : Set G) :=
      sup_le h.sylow.le (zpowers_le.2 hxH)
    exact hxS (le_of_isSylowIn_of_le h.sylow le_sup_left hTH hT2 (Subgroup.mem_sup_right
      (Subgroup.mem_zpowers x)))
  have hSP' : P = S := le_antisymm hPS hSP
  exact hSP' ▸ hP

theorem isSylowIn_of_fam (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S) {H : Subgroup G}
    (hF : Fam16 M U S H) : IsSylowIn 2 S H :=
  isSylowIn_restrict (h.isSylowIn_centralizer h1 hS) hF.1 hF.2.1

theorem pCoreOf_le_S (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S) {H : Subgroup G}
    (hF : Fam16 M U S H) : pCoreOf 2 H ≤ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (h.isSylowIn_of_fam h1 hS hF).le_of_normal (CFSG.LieType.BorelTits.pCoreOf_le 2 _) ?_
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 _)
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (CFSG.LieType.BorelTits.pCoreOf_le 2 _)]
  exact CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 _

theorem pCoreOf_le_cTilde (h1 : W16One G) (hS : Std15 G) (h : Cex16 M V₀ V U S)
    {H : Subgroup G} (hF : Fam16 M U S H) : pCoreOf 2 H ≤ F11.CTilde M V₀ V :=
  (h.pCoreOf_le_S h1 hS hF).trans h.S_le_cTilde

end Cex16

end CFSG.LocalAnalysis.WeakClosure81
