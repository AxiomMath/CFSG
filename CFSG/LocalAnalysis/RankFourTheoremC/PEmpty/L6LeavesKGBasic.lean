module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KGB

open CFSG.Open Subgroup

variable {A : Type} [Group A]

theorem mem_of_pow_mem {K S : Subgroup A} (hS : S ≤ normalizer (K : Set A)) (hS2 : IsPGroup 2 S)
    {y : A} (hy : y ∈ K ⊔ S) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hyq : y ^ q = 1) : y ∈ K := by
  obtain ⟨s, hsS, k, hkK, rfl⟩ := chevTools_mem_sup_eq_mul hS hy
  obtain ⟨a, ha⟩ := hS2 ⟨s, hsS⟩
  have hsa : s ^ (2 ^ a) = 1 := by simpa using congrArg Subtype.val ha
  obtain ⟨k', hk', hm⟩ := pow_mul_mem_of_normalizes (hS hsS) hkK (2 ^ a)
  rw [hsa, one_mul] at hm
  have hcop : Nat.Coprime (2 ^ a) q :=
    Nat.Coprime.pow_left a ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq.one_lt
  have hpow : (s * k) ^ (2 ^ a * r) = s * k := by
    have h1 : (s * k) ^ (2 ^ a * r) = (s * k) ^ ((2 ^ a * r) % q) := by
      conv_lhs => rw [← Nat.div_add_mod (2 ^ a * r) q, pow_add, pow_mul, hyq, one_pow, one_mul]
    rw [h1, hr, pow_one]
  rw [← hpow, pow_mul, hm]
  exact K.pow_mem hk' r

variable [Finite A]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KGB
