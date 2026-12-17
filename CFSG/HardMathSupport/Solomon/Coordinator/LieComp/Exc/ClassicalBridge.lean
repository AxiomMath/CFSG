module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.NotA6
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Export
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Shared.RankThree.PartTwo.Census.Carrier.SpinDOdd

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.Open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.ComponentClassification.CatLeaf
  CFSG.ComponentClassification.CatLeafProof TauCeti CFSG.Yardstones.Md0ec50421ce4
  CFSG.Adapters.RankTwoModelTransports

set_option linter.unusedSectionVars false

theorem ringChar_eq_of_natCard_eq_pow {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p ^ f) (_hf : 1 ≤ f) : ringChar K = p := by
  have : Fintype K := Fintype.ofFinite K
  have : CharP K (ringChar K) := ringChar.charP K
  obtain ⟨n, hq, hcard⟩ := FiniteField.card K (ringChar K)
  have hd : ringChar K ∣ p ^ f := by
    rw [← hK, Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self _ n.pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)


theorem lieModel_plus_chev {G : Type} [Group G] {n p f : ℕ}
    (h : LieModel G .POmegaPlus n p f) :
    IsChevSimple p G ∧ IsEmpty (G ≃* alternatingGroup (Fin 6)) := by
  have hadm := h.admissible
  have hn4 : 4 ≤ n := hadm.2.2
  have hp : p.Prime := hadm.1
  have hf : 0 < f := hadm.2.1
  refine ⟨?_, isEmpty_alt6_of_lieModel_n h ?_⟩
  · rcases h with ⟨-, hmod⟩ | ⟨hn0, ht, -⟩ | ⟨hn0, ht, -⟩ | ⟨hn0, ht, -⟩
    · obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := hmod
      have : Fintype K := Fintype.ofFinite K
      have hring : ringChar K = p := ringChar_eq_of_natCard_eq_pow hp hK hf
      have := LocalAnalysis.GLTheoremA.I141F.isChevSimple_congr' e.symm (isChevSimple_statedProj_plus_gen (K := K) n hn4)
      rwa [hring] at this
    all_goals simp [chevalleyExceptionalTags, reeTitsTags] at ht
  · simp only [lieSylowExponent]
    have h12 : 12 ≤ n * (n - 1) := by
      calc 12 = 4 * 3 := by norm_num
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn4 (by omega)
    nlinarith

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
