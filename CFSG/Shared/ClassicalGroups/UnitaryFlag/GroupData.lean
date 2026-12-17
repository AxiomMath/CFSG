module

public import CFSG.ClassicalGroups.UnitaryFlag.GroupData
import CFSG.LinearAlgebra.LinearGroups.UnitaryOrder

namespace CFSG.StandardType.SCFourCover
open CFSG.LieType.Universal.Unitary (SU)
open CFSG.LieType.BorelTits (unitaryInvolution)
open CFSG.LocalAnalysis.ComponentInitial (UnitaryFieldData)
open CFSG.ClassicalGroups.UnitaryFlag (gramForm_isSymm gramForm_separatingLeft unitarySU unitarySU_eq_gramSU card_gramSU)
variable {F : Type} [Field F] [Finite F] [CharP F 2] {f : ℕ}

public theorem natCard_su (hF : Nat.card F = (2 ^ f) ^ 2) (hf : 1 ≤ f) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.card ↥(SU (unitaryInvolution F 2 f) k) : ℤ) = ((2 ^ f : ℕ) : ℤ) ^ (k * (k - 1) / 2) *
      ∏ i ∈ Finset.Icc 2 k, (((2 ^ f : ℕ) : ℤ) ^ i - (-1) ^ i) := by
  have hU : UnitaryFieldData 2 f F := ⟨Nat.prime_two, hf, by rw [hF, ← pow_mul, mul_comm]⟩
  have hord := (CFSG.LinearGroups.unitary_full_group_order hU
    (gramForm_isSymm hU (G := (1 : Matrix (Fin k) (Fin k) F)) (by simp))
    (gramForm_separatingLeft hU (by simp)) (Module.finrank_fin_fun F) hk).2.1
  rw [Nat.card_congr (CFSG.LieType.Universal.Unitary.equivStatedSU hF k).toEquiv,
    show CFSG.Open.StatedSU k (2 ^ f) F = unitarySU 2 f F k from rfl, unitarySU_eq_gramSU hU,
    card_gramSU, hord]

end CFSG.StandardType.SCFourCover

namespace CFSG.GH74.GLS.Stage2.Final.ModelOrd
open Matrix
open CFSG.Assembly.LowTwoRank
open CFSG.GH74.L5U5
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LinearGroups
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
variable {F : Type} [Field F] {p : ℕ} {f : ℕ}

public theorem card_statedSU_int (h : UnitaryFieldData p f F) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card ↥(StatedSU n (p ^ f) F) : ℤ) =
      ((p ^ f : ℕ) : ℤ) ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 2 n, (((p ^ f : ℕ) : ℤ) ^ i - (-1) ^ i) := by
  have hU := (unitary_full_group_order h
    (gramForm_isSymm h (G := (1 : Matrix (Fin n) (Fin n) F)) (by simp))
    (gramForm_separatingLeft h (by simp)) (Module.finrank_fin_fun _) hn).2.1
  rw [show StatedSU n (p ^ f) F = unitarySU p f F n from rfl, unitarySU_eq_gramSU h, card_gramSU,
    hU]

end CFSG.GH74.GLS.Stage2.Final.ModelOrd

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Matrix
open Subgroup
open CFSG
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem card_unitarySU_three (h : UnitaryFieldData p f K) :
    Nat.card (unitarySU p f K 3) = (p ^ f) ^ 3 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 3 + 1) := by
  have := h.finite
  have hsymm : (gramForm h (1 : Matrix (Fin 3) (Fin 3) K)).IsSymm :=
    gramForm_isSymm h (by simp [Matrix.map_one])
  have hsep : (gramForm h (1 : Matrix (Fin 3) (Fin 3) K)).SeparatingLeft :=
    gramForm_separatingLeft h (by simp)
  have hSU := (CFSG.LinearGroups.unitary_full_group_order h hsymm hsep
    (Module.finrank_fin_fun K) (by norm_num)).2.1
  rw [unitarySU_eq_gramSU h, card_gramSU]
  have hprod : ∏ i ∈ Finset.Icc 2 3, (((p ^ f : ℕ) : ℤ) ^ i - (-1) ^ i) =
      (((p ^ f : ℕ) : ℤ) ^ 2 - 1) * (((p ^ f : ℕ) : ℤ) ^ 3 + 1) := by
    rw [show Finset.Icc 2 3 = {2, 3} by rfl, Finset.prod_pair (by norm_num)]
    ring
  rw [hprod] at hSU
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ h.prime.pos
  have hq2 : 1 ≤ (p ^ f) ^ 2 := Nat.one_le_pow _ _ hq
  zify [hq2]
  rw [hSU]
  norm_num
  ring

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Matrix
open CFSG.Open (StatedSU)
open CFSG.LocalAnalysis.ComponentInitial (UnitaryFieldData)
open CFSG.ClassicalGroups.UnitaryFlag

public theorem int_card_statedSU {p f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (StatedSU n (p ^ f) K) : ℤ) =
      ((p ^ f : ℕ) : ℤ) ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 2 n, (((p ^ f : ℕ) : ℤ) ^ i - (-1) ^ i) := by
  have hU := (CFSG.LinearGroups.unitary_full_group_order h
    (gramForm_isSymm h (G := (1 : Matrix (Fin n) (Fin n) K)) (by simp))
    (gramForm_separatingLeft h (by simp)) (Module.finrank_fin_fun K) hn).2.1
  rw [show StatedSU n (p ^ f) K = unitarySU p f K n from rfl, unitarySU_eq_gramSU h, card_gramSU,
    hU]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
