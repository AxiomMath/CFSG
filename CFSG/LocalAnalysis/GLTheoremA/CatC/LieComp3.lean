module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.ChevQ
public import CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ.OddTop
import CFSG.Shared.RankThree.PartOne.TCB.SchreierFinal_2

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.Yardstones.Md0ec50421ce4
  CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.Coordinator.LieComp
  CFSG.Yardstones.Md42047359a2a

section ChevDownThree

set_option linter.unusedSectionVars false

theorem kdChevDownQ_three_of_lieComp (h : LieComp.LieCompAll) (q : ℕ) : KDChevDownQ 3 q := by
  intro S _ _ hS hna hchev α hα I hI
  by_cases hα1 : α = 1
  · subst hα1
    rw [kdc_fixSubgroup_one] at hI
    obtain ⟨e⟩ := rtd_nonempty_pSimple_equiv_top Nat.prime_three hna hI
    exact chev_isChevSimple_of_mulEquiv e hchev
  · have hA : KDAmbSolv 3 := kdAmbSolv_holds Nat.prime_three (by norm_num) u42_fixSubgroup_solvable
    have hInner : KDChevInner 3 :=
      kdChevInner_of Nat.prime_three (by norm_num)
        (kdCharP_of_lieQConstrainedInner Nat.prime_three
          (CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ.lieQConstrainedInner_odd
            Nat.prime_three (by norm_num))) hA
    rcases hchev with ⟨i, hi, ⟨e⟩⟩ | ⟨i, hi, ⟨e⟩⟩
    · cases i with
      | cyclic r hr => exact (show False from hi).elim
      | alternating n hn => exact (show False from hi).elim
      | sporadic s => exact (show False from hi).elim
      | lie d =>
        have hd : d.1.characteristic = q := hi
        have hC := (h S hS hna d ⟨e⟩ α hα I hI).1.chev
        rw [YS08.LieQ.lieIndexChar_eq_characteristic, hd] at hC
        exact hC
    · exact (kdAmbDownQ_holds (q := q) Nat.prime_three (by norm_num) hInner hA)
        S i hi ⟨e⟩ α hα hα1 I hI

end ChevDownThree

section ChevClosureThree

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [Finite G]

theorem chevClosureQAt_three_of_lieComp (h : LieComp.LieCompAll) : ChevClosureQAt G 3 :=
  chevClosureQAt_of_kdChevDownQ HardMathSupport.Solomon.Coordinator.input18_3_4_holds
    (fun q _ => kdChevDownQ_three_of_lieComp h q)

theorem chevClosureQAt_of_lieComp_lieComps (h3 : LieComp.LieCompAll)
    (h5 : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ F, LieComp.LieCompsOn p F)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ChevClosureQAt G p := by
  by_cases hp3 : p = 3
  · subst hp3
    exact chevClosureQAt_three_of_lieComp h3
  · exact chevClosureQAt_of_lieComps (h5 p hp (Nat.Prime.five_le_of_ne_two_of_ne_three hp hp2 hp3))
      (CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ.lieQConstrainedInner_odd hp hp2)

end ChevClosureThree

end CFSG.LocalAnalysis.GLTheoremA
