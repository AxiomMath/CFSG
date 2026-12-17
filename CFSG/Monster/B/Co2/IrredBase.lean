
module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Monster.B.Co2.MatrixWBase
import CFSG.Mathlib.Data.Bool.Basic
public import Certificates.Certificate3027
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Irred

@[expose] public noncomputable section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Monster.B.Co2

open CFSG.Monster CFSG.Monster.Code CFSG.Monster.SpinLattice CFSG.Monster.ScalarKernel
  CFSG.Monster.Visible CFSG.Monster.VisCert CFSG.Monster.VisQuot CFSG.Certificates
  CFSG.Monster.B.Short

attribute [local irreducible] Native.chainStrong Native.strongInv Native.chainLevels
  Native.chainWords Native.pairPerms Native.chainOrbits Native.permutations Native.vectors
  Native.genRecords Native.vecPos Native.permInv Native.colArr Native.colOf Native.rowMinusI

structure IrredFacts : Prop where
  row_size : Native.rowSel.size = 22
  col_size : Native.colSel.size = 22
  colArr_size : Native.colArr.size = 22
  row_lt : ∀ k < 22, Native.rowSel[k]!.1 < 24 ∧ Native.rowSel[k]!.2 < 22
  row_span : ∀ t < 22, Native.actD 22 (Native.rowSel.map fun p => Native.rowMinusI p.1 p.2)
    Native.rowInv[t]! = 1 <<< t
  col_lt : ∀ k < 22, Native.colSel[k]!.1 < 24 ∧ Native.colSel[k]!.2 < 22
  col_bit : ∀ k < 22, ∀ t < 22, Native.colArr[k]!.testBit t =
    (Native.rowMinusI Native.colSel[k]!.1 t).testBit Native.colSel[k]!.2
  col_span : ∀ t < 22, Native.actD 22 Native.colArr Native.colInv[t]! = 1 <<< t

theorem irredFacts : IrredFacts := by
  have h := CertificateChecks.Batch3027.irredCheck_eq_true
  simp only [Native.irredCheck, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, fun k hk => ?_, fun t ht => ?_, fun k hk => ?_, fun k hk t ht => ?_,
    fun t ht => ?_⟩
  · have := allLt_spec h4 hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · simpa using allLt_spec h5 ht
  · have := allLt_spec h6 hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · simpa using allLt_spec (allLt_spec h7 hk) ht
  · simpa using allLt_spec h8 ht

theorem sub_eq_add' (x y : Wv v0) : x - y = x + y := by rw [sub_eq_add_neg, TwoA.Unitary.neg_W]

theorem bvec_one_shiftLeft22 (t : ℕ) (s : Fin 22) :
    bvec 22 (1 <<< t) s = if (s : ℕ) = t then 1 else 0 := by
  rw [bvec_apply, pow_testBit]
  by_cases h : (s : ℕ) = t <;> simp [h]

end CFSG.Monster.B.Co2
