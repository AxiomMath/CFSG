module

public import CFSG.LocalAnalysis.UniquenessCase.UCKQSDispatch
import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AltBlocksOrder
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UCK

open CFSG.Open Equiv Equiv.Perm

theorem exists_elemAbelian_four_alt {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h4 : 4 * p ≤ n) :
    ∃ E : Subgroup (alternatingGroup (Fin n)), IsElemAbelian p E ∧ Nat.card E = p ^ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ⟩ := exists_injective_pi_alt (k := 4) (m := p) (n := n) h4
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p (qsAlt_prime_dvd_card hp hp2)
  set C : Subgroup (alternatingGroup (Fin p)) := Subgroup.zpowers c
  have hCcard : Nat.card C = p := by rw [Nat.card_zpowers, hc]
  have hCcomm : ∀ x y : C, x * y = y * x := (Subgroup.zpowers_isMulCommutative c).is_comm.comm
  have hCexp : ∀ x : C, x ^ p = 1 := fun x => by
    have h := pow_card_eq_one' (x := x)
    rwa [hCcard] at h
  set j : (Fin 4 → C) →* (Fin 4 → alternatingGroup (Fin p)) := C.subtype.compLeft (Fin 4)
  have hj : Function.Injective j := fun x y hxy => funext fun i => Subtype.ext (congrFun hxy i)
  have hcard4 : Nat.card (Fin 4 → C) = p ^ 4 := by
    rw [Nat.card_fun, hCcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  set ψ := φ.comp j
  have hψ : Function.Injective ψ := hφ.comp hj
  refine ⟨ψ.range, ⟨⟨⟨fun x y => Subtype.ext ?_⟩⟩, ?_⟩, ?_⟩
  · obtain ⟨_, a, rfl⟩ := x
    obtain ⟨_, b, rfl⟩ := y
    simp only [Subgroup.coe_mul]
    rw [← map_mul, ← map_mul, show a * b = b * a from funext fun i => hCcomm (a i) (b i)]
  · rintro _ ⟨a, rfl⟩
    rw [← map_pow, show a ^ p = 1 from funext fun i => hCexp (a i), map_one]
  · exact (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv).symm.trans hcard4

theorem pcaAlt_holds : PCAAlt := by
  intro n hn p hp hp5
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  by_cases h4 : n < 4 * p
  · have hsq : 4 * p ≤ p ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right p (by omega)
    refine PCentralAbelianAt.of_factorization_le hp2 ?_
    rw [CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AltBlocks.factorization_card_alternatingGroup_fin
      hp hp2 (by omega) (lt_of_lt_of_le h4 hsq)]
    have hdiv : n / p < 4 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
    omega
  · push Not at h4
    obtain ⟨E, hE, hEcard⟩ := exists_elemAbelian_four_alt hp hp2 h4
    exact PCentralAbelianAt.of_elemAbelian hp hE hEcard le_rfl

end CFSG.LocalAnalysis.UniquenessCase.UCK
