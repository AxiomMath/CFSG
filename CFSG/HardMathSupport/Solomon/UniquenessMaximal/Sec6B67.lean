module

public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7Interface
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma32
public import CFSG.LocalAnalysis.GLTheoremB.Lemma23Proof
public import CFSG.LocalAnalysis.GLTheoremB.PCompBasics
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CentralComponentLifts

public section

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator

@[expose] def InputL34Cover : Prop :=
  ∀ (Y : Type) [Group Y] [Finite Y], CFSG.Open.IsQuasisimple Y →
    IsLThreeFour (Y ⧸ CFSG.pCore 3 Y) → IsLThreeFour Y ∨ IsSLThreeFour Y

section Quasisimple

variable {G : Type*} [Group G] [Finite G]

end Quasisimple

section Main

variable {G : Type} [Group G] [Finite G]

theorem le_glbCore_of_isInGOne {B K : Subgroup G} (h : IsInGOne 3 B K) : K ≤ GLBCore 3 3 B := by
  have hK : K ≤ bClosure B K := by
    refine le_trans ?_ (le_iSup₂ (f := fun (b : G) (_ : b ∈ B) => GLBConj b K) 1 B.one_mem)
    simp only [GLBConj, inv_one, map_one]
    exact fun x hx => ⟨x, hx, rfl⟩
  have hcore : coreIn 3 3 B (bClosure B K) ≤ GLBCore 3 3 B := by
    refine iSup₂_le fun Q hQ => ?_
    exact inf_le_right.trans (le_sSup ⟨Q, hQ.1, hQ.2, rfl⟩)
  exact hK.trans (h ▸ hcore)

omit [Finite G] in
theorem isLThreeFour_quotient_of_oPrimeP {K : Subgroup G}
    (h : IsLThreeFour (↥K ⧸ CFSG.HardMathSupport.Solomon.LocalBalance.oPrimeP 3 ↥K)) :
    IsLThreeFour ((↥K ⧸ GLAPPrimeCore 3 ↥K) ⧸ CFSG.pCore 3 (↥K ⧸ GLAPPrimeCore 3 ↥K)) := by
  obtain ⟨F, hF, hfin, hcard, ⟨e⟩⟩ := h
  refine ⟨F, hF, hfin, hcard, ⟨?_⟩⟩
  set N := GLAPPrimeCore 3 ↥K
  set M := CFSG.HardMathSupport.Solomon.LocalBalance.oPrimeP 3 ↥K with hM
  have hNM : N ≤ M := by
    intro n hn
    show QuotientGroup.mk' N n ∈ CFSG.pCore 3 (↥K ⧸ N)
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 hn]
    exact one_mem _
  have hmap : M.map (QuotientGroup.mk' N) = CFSG.pCore 3 (↥K ⧸ N) :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) _
  exact ((QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient N M hNM)).trans e

open CFSG.HardMathSupport.Solomon.LocalBalance in
theorem prop67_of_lemma31 (h31 : Lemma31) (hL34 : InputL34Cover) (_hON : InputONGroup)
    (hS : GLStanding G 4 3) {B : Subgroup G} (hB : IsBOneMax 3 B) : Prop67Out B := by
  intro x hxB hx1 K hK hnslob hKM
  have hsc : IsSCp 3 ⊤ B := lemma23_proved G 4 3 hS B hB
  refine ⟨⟨x, hxB, hx1, hK⟩, ?_, hKM⟩
  have hq := LocalBalance.isQuasisimple_quot_of_component Nat.prime_three hK
  rcases h31 G 4 3 hS B hB.1 hsc x hxB hx1 K hK with h | h | h | h | h
  · exact absurd h hnslob
  · exact absurd (le_glbCore_of_isInGOne h) hKM
  · have h3 := isLThreeFour_quotient_of_oPrimeP h.2.2.1
    rcases hL34 _ hq h3 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (h.2.2.1))
  · exact absurd h.1 (by norm_num)

end Main

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
