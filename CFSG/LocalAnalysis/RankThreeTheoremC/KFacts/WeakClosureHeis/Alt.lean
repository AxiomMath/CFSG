module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureHeis.FamilyTools
import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AltBlocksOrder
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

open CFSG.Open Equiv Equiv.Perm

theorem sdAlt_holds : SDAlt := by
  intro n hn p hp hp5
  have hp2 : p ≠ 2 := by omega
  by_cases h4 : n < 4 * p
  ·
    have hsq : 4 * p ≤ p ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right p (by omega)
    refine SylowDichotomyAt.of_factorization_le ?_
    rw [CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AltBlocks.factorization_card_alternatingGroup_fin
      hp hp2 (by omega) (lt_of_lt_of_le h4 hsq)]
    have hdiv : n / p < 4 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
    omega
  ·
    push Not at h4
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
      with hjdef
    have hj : Function.Injective j := fun x y hxy =>
      funext fun i => Subtype.ext (congrFun hxy i)
    have hcard4 : Nat.card (Fin 4 → C) = p ^ 4 := by
      rw [Nat.card_fun, hCcard, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hjcomm : ∀ x y : Fin 4 → C, x * y = y * x := fun x y =>
      funext fun i => hCcomm (x i) (y i)
    have hjexp : ∀ x : Fin 4 → C, x ^ p = 1 := fun x => funext fun i => hCexp (x i)
    set ψ := φ.comp j with hψdef
    have hψ : Function.Injective ψ := hφ.comp hj
    have hEel : IsElemAbelian p ψ.range := isElemAbelian_range_of_comm' ψ hjcomm hjexp
    have hEcard : Nat.card ψ.range = p ^ 4 :=
      (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv).symm.trans hcard4
    exact SylowDichotomyAt.of_elemAbelian hp hEel hEcard le_rfl

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
