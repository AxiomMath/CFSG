module

public import CFSG.CGT.PushingUpLit.LIT.Foote.Blocks
import CFSG.LocalAnalysis.ComponentClassification.TightEmbeddingConjugate
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherTightEmbeddingData
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.CGT.PushingUpLit.LIT.Foote

open CFSG CFSG.CGT.PushingUpLit CFSG.ABGLocalTools
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem QBlock.conj {K : Subgroup G} (h : QBlock K) (g : G) : QBlock (rightConjugate K g) := by
  let e : ↥K ≃* ↥(rightConjugate K g) := (MulAut.conj g⁻¹).subgroupMap K
  refine ⟨isShortGroup_of_mulEquiv e h.short, ?_⟩
  refine LocalCores.isQuasisimple_of_surjective h.quasisimple (quotTopEquiv e).toMonoidHom
    (quotTopEquiv e).surjective ?_
  rw [(MonoidHom.ker_eq_bot_iff _).2 (quotTopEquiv e).injective]
  exact bot_le

theorem mem_normalizer_of_commute {B T : Subgroup G} (hB : TightlyEmbedded B) (hT : IsPGroup 2 T)
    (hT1 : T ≠ ⊥) (hTB : T ≤ B) {q : G} (hq : ∀ t ∈ T, q * t = t * q) :
    q ∈ Subgroup.normalizer (B : Set G) :=
  centralizer_two_subgroup_le B T hB hT hTB hT1
    (Subgroup.mem_centralizer_iff.mpr fun t ht => (hq t ht).symm)

theorem eq_of_isSylowOf_le {K N T : Subgroup G} (hperf : ⁅K, K⁆ = K) (hNK : N ≤ K)
    (hN : ∀ g ∈ K, ∀ n ∈ N, g * n * g⁻¹ ∈ N) (hT : IsSylowOf 2 T K) (hTN : T ≤ N) : N = K := by
  classical
  have hnormM : (N.subgroupOf K).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      simpa using hN g g.2 n hn⟩
  set M := N.subgroupOf K with hM
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hKperf : Group.IsPerfect ↥K := Subgroup.isPerfect_iff.2 hperf
  obtain ⟨B, hB⟩ := hT
  have hBM : (B : Subgroup ↥K) ≤ M := by
    intro b hb
    have hbT : (b : G) ∈ T := hB ▸ ⟨b, hb, rfl⟩
    exact hTN hbT
  have hBcard : Nat.card B = 2 ^ (Nat.card ↥K).factorization 2 := Sylow.card_eq_multiplicity B
  have hdvd : 2 ^ (Nat.card ↥K).factorization 2 ∣ Nat.card M := by
    rw [← hBcard]
    exact Subgroup.card_dvd_of_le hBM
  have hodd : Odd M.index := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2i : 2 ∣ M.index := by omega
    have hK0 : Nat.card ↥K ≠ 0 := Nat.card_pos.ne'
    apply Nat.pow_succ_factorization_not_dvd hK0 Nat.prime_two
    have h3 : 2 ^ ((Nat.card ↥K).factorization 2 + 1) ∣ Nat.card M * M.index := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul hdvd h2i
    rwa [Subgroup.card_mul_index] at h3
  have hQodd : Odd (Nat.card (↥K ⧸ M)) := hodd
  by_contra hne
  have hMtop : M ≠ ⊤ := by
    intro h
    apply hne
    refine le_antisymm hNK fun x hx => ?_
    have : (⟨x, hx⟩ : ↥K) ∈ M := by rw [h]; trivial
    exact this
  have : Nontrivial (↥K ⧸ M) := by
    have h1 : M.index ≠ 1 := fun h => hMtop (Subgroup.index_eq_one.1 h)
    have h2 : 1 < Nat.card (↥K ⧸ M) := by
      have := Nat.card_pos (α := ↥K ⧸ M)
      have h3 : Nat.card (↥K ⧸ M) = M.index := rfl
      omega
    exact Finite.one_lt_card_iff_nontrivial.1 h2
  exact Group.IsPerfect.not_isSolvable (↥K ⧸ M) (CFSG.FeitThompson.isSolvable_of_odd_natCard _ hQodd)

theorem commutator_eq_bot_of_sylow {A B T : Subgroup G} (hA : ⁅A, A⁆ = A)
    (hT : IsSylowOf 2 T A) (hAB : A ≤ Subgroup.normalizer (B : Set G)) (hTB : ⁅T, B⁆ = ⊥) :
    ⁅A, B⁆ = ⊥ := by
  have hTC : T ≤ Subgroup.centralizer (B : Set G) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.1 hTB
  have heq := eq_of_isSylowOf_le hA (inf_le_left : A ⊓ Subgroup.centralizer (B : Set G) ≤ A)
    (inf_centralizer_normal hAB) hT (le_inf hT.le hTC)
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.2 (heq ▸ inf_le_right)

omit [Finite G] in
theorem even_card_of_isPGroup {T K : Subgroup G} (hT : IsPGroup 2 T) (hT1 : T ≠ ⊥) (hTK : T ≤ K) :
    Even (Nat.card K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Nat.card T := by
    rcases hT.card_eq_or_dvd with h | h
    · exact absurd ((Subgroup.eq_bot_iff_card T).2 h) hT1
    · exact h
  exact even_iff_two_dvd.2 (h2.trans (Subgroup.card_dvd_of_le hTK))

end CFSG.CGT.PushingUpLit.LIT.Foote
