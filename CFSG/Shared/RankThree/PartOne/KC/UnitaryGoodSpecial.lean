module

public import CFSG.RankThree.PartOne.KC.UnitaryGoodSpecial
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open Polynomial
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartOne.KCUnitary
open CFSG.RankThree.PartOne.KCPrimary
open CFSG.RankThree.PartOne
open CFSG.HardMathSupport.Dickson.Sec6
universe u
variable {ℓ : ℕ} {f : ℕ} {K : Type} [Field K] {hK : UnitaryFieldData ℓ f K} {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : V →ₛₗ[hK.bar] V →ₗ[K] K} {x : LinearMap.GeneralLinearGroup K V}

public theorem isSolvable_orbitFactor_of_not_good (hq : 2 ≤ ℓ ^ f)
    (H : UnitaryPrimaryData hK.bar B x) (a : primaryFactors (x : Module.End K V))
    (ha : ¬ IsGoodBlock hK x a) : Group.IsSolvable ↥(orbitFactor B x (a : K[X])) := by
  have := Up34Chev2.finite_gl_of_unitaryFieldData (V := V) hK
  by_cases hm : 2 ≤ primaryMultiplicity (x : Module.End K V) (a : K[X])
  · have hself : dualPoly hK.bar (a : K[X]) = a := by
      by_contra hne
      exact ha ⟨hm, fun h => absurd h hne⟩
    have hbad : (primaryMultiplicity (x : Module.End K V) (a : K[X]),
        ℓ ^ (f * (a : K[X]).natDegree)) ∈ ({(2, 2), (2, 3), (3, 2)} : Set (ℕ × ℕ)) := by
      by_contra hnot
      exact ha ⟨hm, fun _ => hnot⟩
    obtain ⟨h1, h2, h3⟩ := card_orbitFactor_exceptional H a hself
    apply isSolvable_of_card_primeFactors_le_two
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hbad
    rcases hbad with ⟨hm', hQ⟩ | ⟨hm', hQ⟩ | ⟨hm', hQ⟩
    · rw [h1 hm' hQ, show (18 : ℕ) = 2 * 3 ^ 2 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
        Nat.Prime.primeFactors Nat.prime_two]
      decide
    · rw [h2 hm' hQ, show (96 : ℕ) = 2 ^ 5 * 3 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
        Nat.Prime.primeFactors Nat.prime_three]
      decide
    · rw [h3 hm' hQ, show (648 : ℕ) = 2 ^ 3 * 3 ^ 4 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
      decide
  · have hm1 : primaryMultiplicity (x : Module.End K V) (a : K[X]) ≤ 1 := by omega
    have hS := (I1431.t6psuh_specialBlockFacts_of_mult_le_one hq H a hm1).abelian hm1
    exact Group.isSolvable_of_comm fun g g' => Subtype.ext (hS g g.2 g' g'.2).eq

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
