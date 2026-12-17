module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection11.Basic
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection10.PFsection10_11
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection6.lemma_6_5_a
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection6.lemma_6_3_a_1
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.PFsection6_2
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.PFsection6_3
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.PFsection6_5_b
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.PFsection2_7_11
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.PFsection8_5_a
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.PFsection8_5_b
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.PFsection8_8
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.SourceTypePBridge
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.PFsection4_4
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_7
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_8
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_9
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.RealVirtualParity
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_3
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_4
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_6
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_7
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_11
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.PFsection4_5_to_10
import CFSG.Mathlib.Algebra.Group.Pointwise.Set.Card
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Basic.Complex.Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Complement
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.LinearAlgebra.BilinearForm.Properties
import CFSG.Mathlib.NumberTheory.MulChar.Duality
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 11: Theorem (11.9)
-/

noncomputable section

open scoped BigOperators Pointwise

attribute [local instance] Fintype.ofFinite

attribute [local instance] commutatorElement
attribute [local instance] IsMulCommutative.instCommGroup

namespace CFSG.Section11
universe u v w
open Section1 Section2 Section3 Section4

/-- `CFSG.derivedSubgroup` is an `abbrev` for the deprecated `derivedSeries G 1`, whose head
no longer matches Mathlib's `Subgroup.derivedSeries` instances; record the characteristic
(and hence normal) instance locally. Public so it is usable in public theorem statements. -/
public local instance instDerivedSubgroupCharacteristic_sec11_9 (G : Type u) [Group G] :
    (derivedSubgroup G).Characteristic :=
  Subgroup.derivedSeries_characteristic G 1

/-! ## (11.9) -/


/-! ## Proof placeholders -/

/-- Proof placeholder for `theorem_11_1_statement`. -/
public theorem theorem_11_1
    (p q : ℕ)
    : p.Prime → q.Prime → Odd p → Odd q → p ≠ q → p ^ q > 4 * q ^ 2 + 1 := by
  intro hp hq hpodd hqodd hpq
  have pow3_bound : ∀ n : ℕ, 5 ≤ n → 4 * n ^ 2 + 1 < 3 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
        have hineq : 4 * (n + 1) ^ 2 + 1 ≤ 3 * (4 * n ^ 2 + 1) := by
          nlinarith
        calc
          4 * (n + 1) ^ 2 + 1 ≤ 3 * (4 * n ^ 2 + 1) := hineq
          _ < 3 * 3 ^ n := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ = 3 ^ (n + 1) := by ring
  have hp_ne_two : p ≠ 2 := by
    intro h
    subst p
    have hmod := Nat.odd_iff.mp hpodd
    norm_num at hmod
  have hp_ge_three : 3 ≤ p := by
    have hp_two : 2 ≤ p := hp.two_le
    omega
  by_cases hq3 : q = 3
  · subst q
    have hp_ne_three : p ≠ 3 := by
      intro hp3
      exact hpq hp3
    have hp_ne_four : p ≠ 4 := by
      intro h
      subst p
      have hmod := Nat.odd_iff.mp hpodd
      norm_num at hmod
    have hp_ge_five : 5 ≤ p := by
      omega
    have hpow : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge_five 3
    norm_num at hpow ⊢
    omega
  · have hq_ne_two : q ≠ 2 := by
      intro h
      subst q
      have hmod := Nat.odd_iff.mp hqodd
      norm_num at hmod
    have hq_ne_four : q ≠ 4 := by
      intro h
      subst q
      have hmod := Nat.odd_iff.mp hqodd
      norm_num at hmod
    have hq_ge_five : 5 ≤ q := by
      have hq_two : 2 ≤ q := hq.two_le
      omega
    have hbase : 4 * q ^ 2 + 1 < 3 ^ q := pow3_bound q hq_ge_five
    have hpq_ge : 3 ^ q ≤ p ^ q := Nat.pow_le_pow_left hp_ge_three q
    exact lt_of_lt_of_le hbase hpq_ge

/-- Hypothesis `(11.2)` already contradicts coherence of the full family by `(10.8)`. -/
private theorem theorem_11_3_not_coherent_S_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ¬ Section6.coherentFamily S τ := by
  intro h11
  exact (Section10.theorem_10_8_supported M MF W1 W2 (section16HatW W1 W2) S τ) h11.1

/-- The explicit PF `(6.3)` package needed in the proof of `(11.3)`.

In the source this is obtained by replacing the `(6.3)` symbols
`L, K, M, H, H₁` by `M, M', 1, HC, H₀C`. -/
private def theorem_11_3_sixThreeData
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  ∃ K M0 H0C HC : Subgroup M,
    Section6.hypothesis_6_1_statement K S τ ∧
    M0.Normal ∧
    H0C.Normal ∧
      HC.Normal ∧
      Section6.inducedKernelFamily K M0 S ∧
      M0 ≤ H0C ∧
      H0C ≤ HC ∧
      HC ≤ K ∧
      Section6.nilpotentQuotient M0 HC ∧
      Section6.inducedKernelFamily K H0C SH0C ∧
      H0C.relIndex HC > 4 * (K.relIndex (⊤ : Subgroup M)) ^ 2 + 1

/-- The concrete `(6.3)` hypotheses after the source substitution
`K = M'`, `M0 = 1`, `H₁ = H₀C`, and `H = HC`. -/
private def theorem_11_3_sixThreeComponents
    {G : Type u}
    [Group G]
    [Finite G]
    (M H C H0 : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  let K : Subgroup M := derivedSubgroup M
  let M0 : Subgroup M := ⊥
  let H0C : Subgroup M := (H0 ⊔ C).subgroupOf M
  let HC : Subgroup M := (H ⊔ C).subgroupOf M
  Section6.hypothesis_6_1_statement K S τ ∧
    M0.Normal ∧
    H0C.Normal ∧
    HC.Normal ∧
    Section6.inducedKernelFamily K M0 S ∧
    M0 ≤ H0C ∧
      H0C ≤ HC ∧
      HC ≤ K ∧
      Section6.nilpotentQuotient M0 HC ∧
      Section6.inducedKernelFamily K H0C SH0C ∧
      H0C.relIndex HC > 4 * (K.relIndex (⊤ : Subgroup M)) ^ 2 + 1

/-- A Section 12 complement whose left factor is normal gives a local
`IsComplement'` in the source order. -/
private theorem theorem_11_3_complementIn_left_normal_isComplement'
    {G : Type u}
    [Group G]
    {D K L : Subgroup G}
    (hcomp : section12ComplementIn D K L)
    (hKnorm : section10NormalIn K D) :
    (K.subgroupOf D).IsComplement' (L.subgroupOf D) := by
  exact (section15_normal_complementIn_isComplement'
    (G := G) (M := D) (K := L) (N := K)
    ⟨hcomp.2.1, hcomp.1, by
      rw [sup_comm]
      exact hcomp.2.2.1, hcomp.2.2.2.symm⟩
    hKnorm).symm

/-- If a right complement is Hall in the overgroup, then the normal left
factor is Hall in the overgroup as well. -/
private theorem theorem_11_3_complementIn_left_isHall_of_right_hall
    {G : Type u}
    [Group G]
    [Finite G]
    {D K L : Subgroup G}
    (hcomp : section12ComplementIn D K L)
    (hKnorm : section10NormalIn K D)
    (hLHall : section16HallSubgroupOf L D) :
    IsHallSubgroup (subgroupPrimeSet K) (K.subgroupOf D) := by
  classical
  let : (K.subgroupOf D).Normal := hKnorm.2
  have hcomp' : (L.subgroupOf D).IsComplement' (K.subgroupOf D) :=
    section15_normal_complementIn_isComplement'
      (G := G) (M := D) (K := L) (N := K)
      ⟨hcomp.2.1, hcomp.1, by
        rw [sup_comm]
        exact hcomp.2.2.1, hcomp.2.2.2.symm⟩
      hKnorm
  rcases hcomp with ⟨hKD, _hLD, _hsup, _hdisj⟩
  rcases hLHall with ⟨hLD, hLHallSub⟩
  refine isHallSubgroup_of (G := D) (π := subgroupPrimeSet K)
    (H := K.subgroupOf D) ?_ ?_
  · intro p hpK
    have hcardK : Nat.card (K.subgroupOf D) = Nat.card K :=
      rankThree_card_subgroupOf_eq K D hKD
    rw [hcardK] at hpK
    exact hpK
  · intro p hpK hpidxK
    have hpLcard : p.val ∣ Nat.card (L.subgroupOf D) := by
      simpa [hcomp'.index_eq_card] using hpidxK
    have hpLπ : p ∈ subgroupPrimeSet L :=
      hLHallSub.p_in_pi_of_p_dvd_card p hpLcard
    have hpKcard : p.val ∣ Nat.card (K.subgroupOf D) := by
      have hcardK : Nat.card (K.subgroupOf D) = Nat.card K :=
        rankThree_card_subgroupOf_eq K D hKD
      rw [hcardK]
      exact hpK
    have hpLidx : p.val ∣ (L.subgroupOf D).index := by
      simpa [hcomp'.symm.index_eq_card] using hpKcard
    exact (hLHallSub.p_in_pi_of_p_dvd_index p hpLidx) hpLπ

/-- If `A` normalizes `C` and intersects it trivially, then the two factors
complement each other inside `A ⊔ C`. -/
private theorem theorem_11_3_sup_isComplement'_of_disjoint_le_normalizer
    {G : Type u}
    [Group G]
    (A C : Subgroup G) :
    Disjoint A C →
      A ≤ Subgroup.normalizer (C : Set G) →
        (A.subgroupOf (A ⊔ C)).IsComplement' (C.subgroupOf (A ⊔ C)) := by
  intro hdisj hAnormC
  have hmul_sup :
      (((A ⊔ C : Subgroup G) : Set G)) = (A : Set G) * (C : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right A C hAnormC
  exact isComplement'_subgroupOf_of_disjoint_mul_eq_univ
    (le_sup_left : A ≤ A ⊔ C) (le_sup_right : C ≤ A ⊔ C) hdisj hmul_sup

/-- The source subgroup index `|HC : H₀C|` agrees with `|H/H₀|` once `C`
is a disjoint normalized factor. -/
private theorem theorem_11_3_relIndex_sup_eq_quotient_card
    {G : Type u}
    [Group G]
    [Finite G]
    (H C H0 : Subgroup G)
    (hH0H : H0 ≤ H)
    [(H0.subgroupOf H).Normal] :
    Disjoint H C →
      H ≤ Subgroup.normalizer (C : Set G) →
        (H0 ⊔ C).relIndex (H ⊔ C) =
          Nat.card (H ⧸ H0.subgroupOf H) := by
  intro hdisj hHnormC
  let HC : Subgroup G := H ⊔ C
  let H0C : Subgroup G := H0 ⊔ C
  have hH0C_le_HC : H0C ≤ HC := by
    dsimp [H0C, HC]
    exact sup_le_sup hH0H le_rfl
  have hdisjH0C : Disjoint H0 C := by
    rw [Subgroup.disjoint_def]
    intro x hxH0 hxC
    exact Subgroup.disjoint_def.mp hdisj (hH0H hxH0) hxC
  have hH0normC : H0 ≤ Subgroup.normalizer (C : Set G) := hH0H.trans hHnormC
  have hcompHC : (H.subgroupOf HC).IsComplement' (C.subgroupOf HC) := by
    dsimp [HC]
    exact theorem_11_3_sup_isComplement'_of_disjoint_le_normalizer H C hdisj hHnormC
  have hcompH0C : (H0.subgroupOf H0C).IsComplement' (C.subgroupOf H0C) := by
    dsimp [H0C]
    exact theorem_11_3_sup_isComplement'_of_disjoint_le_normalizer H0 C hdisjH0C hH0normC
  have hcardHC : Nat.card HC = Nat.card H * Nat.card C := by
    have h := hcompHC.card_mul_card
    dsimp [HC] at h ⊢
    rw [rankThree_card_subgroupOf_eq H (H ⊔ C) le_sup_left,
      rankThree_card_subgroupOf_eq C (H ⊔ C) le_sup_right] at h
    exact h.symm
  have hcardH0C : Nat.card H0C = Nat.card H0 * Nat.card C := by
    have h := hcompH0C.card_mul_card
    dsimp [H0C] at h ⊢
    rw [rankThree_card_subgroupOf_eq H0 (H0 ⊔ C) le_sup_left,
      rankThree_card_subgroupOf_eq C (H0 ⊔ C) le_sup_right] at h
    exact h.symm
  have hcardH0Csub : Nat.card (H0C.subgroupOf HC) = Nat.card H0C :=
    rankThree_card_subgroupOf_eq H0C HC hH0C_le_HC
  have hmulIndex : Nat.card H0C * H0C.relIndex HC = Nat.card HC := by
    rw [Subgroup.relIndex, ← hcardH0Csub]
    exact (H0C.subgroupOf HC).card_mul_index
  have hcardH0sub : Nat.card (H0.subgroupOf H) = Nat.card H0 :=
    rankThree_card_subgroupOf_eq H0 H hH0H
  have hcardH : Nat.card H = Nat.card (H ⧸ H0.subgroupOf H) * Nat.card H0 := by
    rw [← hcardH0sub]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (H0.subgroupOf H)
  have hmain : (Nat.card H0 * Nat.card C) * H0C.relIndex HC =
      (Nat.card H0 * Nat.card C) * Nat.card (H ⧸ H0.subgroupOf H) := by
    calc
      (Nat.card H0 * Nat.card C) * H0C.relIndex HC
          = Nat.card H0C * H0C.relIndex HC := by rw [hcardH0C]
      _ = Nat.card HC := hmulIndex
      _ = Nat.card H * Nat.card C := hcardHC
      _ = (Nat.card (H ⧸ H0.subgroupOf H) * Nat.card H0) * Nat.card C := by
        rw [hcardH]
      _ = (Nat.card H0 * Nat.card C) * Nat.card (H ⧸ H0.subgroupOf H) := by
        ac_rfl
  exact Nat.mul_left_cancel (Nat.mul_pos Nat.card_pos Nat.card_pos) hmain

/-- The Type `P` definition data makes the ambient derived subgroup solvable:
`M' = M_F U` with nilpotent normal kernel `M_F` and nilpotent complement `U`. -/
private theorem theorem_11_3_ambientDerived_solvable_of_typePDefinitionData
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U W1 W2 : Subgroup G) :
    Section8.typePDefinitionData M MF U W1 W2 →
      Group.IsSolvable (ambientDerivedSubgroup M) := by
  intro hPDef
  let D : Subgroup G := ambientDerivedSubgroup M
  rcases hPDef with
    ⟨hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, hUnil, _hW1normU,
      hcomp, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  rcases hMF with ⟨hMFhall, _hMFmax⟩
  rcases hMFhall with ⟨hMFleM, hMFnormM, hMFnil, _hMFhall⟩
  have hDleM : D ≤ M := by
    simpa [D] using (section15_ambientDerived_le (G := G) (M := M))
  have hM_norm_MF : M ≤ Subgroup.normalizer (MF : Set G) := by
    have : (MF.subgroupOf M).Normal := hMFnormM
    exact Subgroup.le_normalizer_of_normal_subgroupOf hMFleM
  have hD_norm_MF : D ≤ Subgroup.normalizer (MF : Set G) :=
    hDleM.trans hM_norm_MF
  have hMFnormD : (MF.subgroupOf D).Normal := by
    simpa [D] using
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hcomp.1).2 hD_norm_MF)
  have hMFnormalInD : section10NormalIn MF D := ⟨by simpa [D] using hcomp.1, hMFnormD⟩
  have hcomp_symm : section12ComplementIn D U MF := by
    refine ⟨hcomp.2.1, hcomp.1, ?_, ?_⟩
    · change ambientDerivedSubgroup M = U ⊔ MF
      rw [hcomp.2.2.1, sup_comm]
    · exact hcomp.2.2.2.symm
  have hcompl : (U.subgroupOf D).IsComplement' (MF.subgroupOf D) :=
    section15_normal_complementIn_isComplement' hcomp_symm hMFnormalInD
  have hMFsub_solv : Group.IsSolvable (MF.subgroupOf D) := by
    have hMFsub_nil : Group.IsNilpotent (MF.subgroupOf D) := by
      have : Group.IsNilpotent MF := hMFnil
      exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe (by simpa [D] using hcomp.1)).symm
    have : Group.IsNilpotent (MF.subgroupOf D) := hMFsub_nil
    infer_instance
  have hquot_solv : Group.IsSolvable (D ⧸ MF.subgroupOf D) := by
    have hUsub_nil : Group.IsNilpotent (U.subgroupOf D) := by
      have : Group.IsNilpotent U := hUnil
      exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hcomp.2.1).symm
    have : Group.IsNilpotent (U.subgroupOf D) := hUsub_nil
    have _ : Group.IsSolvable (U.subgroupOf D) := by infer_instance
    exact Group.isSolvable_of_isSolvable_injective (f := hcompl.QuotientMulEquiv.toMonoidHom)
      hcompl.QuotientMulEquiv.injective
  have : (MF.subgroupOf D).Normal := hMFnormD
  exact GorensteinWalter.isSolvable_of_normal_solvable_quotient_solvable (MF.subgroupOf D)
    hMFsub_solv hquot_solv

/-- The source-facing Type `P` Definition `(8.4)` package stored in Hypothesis
`(11.2)`. -/
public theorem theorem_11_typePDefinitionData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section8.typePDefinitionData M MF U W1 W2 := by
  rintro ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
    _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hModd⟩
  exact hPDef

/-- Hypothesis `(11.2)` contains the upstream PF `(9.2)` setup for its active
Type `P` data. -/
private theorem theorem_11_hypothesis_9_2_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.hypothesis_9_2_statement M MF U W1 W2 q := by
  rintro ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
    _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, hOddAnd92⟩
  exact hOddAnd92.2

/-- If `U` centralizes `MF/H0`, then the ambient commutator `⁅U,H⁆` lies in
`H0` when `H = MF`. This is the formal negation bridge needed to extract the
PF `(9.4)` reduction data from Hypothesis `(11.2)`. -/
private theorem theorem_11_commutator_le_of_quotientCentralizedBy
    {G : Type u}
    [Group G]
    (MF H U H0 : Subgroup G) :
    H = MF →
      Section9.quotientCentralizedBy MF H0 U →
        ⁅U, H⁆ ≤ H0 := by
  intro hHMF hcent
  rw [Subgroup.commutator_le]
  intro u hu h hh
  exact hcent u hu h (by simpa [hHMF] using hh)

/-- The PF `(9.4)` reduction data for the subgroup `H0` chosen in Hypothesis
`(11.2)`, repackaged with `H = MF`. -/
private theorem theorem_11_hoReductionData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hp : Nat.Prime p) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.hoReductionData M MF U W2 H0 ⟨p, hp⟩ := by
  intro h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, hH0H, hH0normM,
      _hp, hquot, hchief, hcomm, hpW2, _hqW1, hPDef, _hOddAnd92⟩
  subst H
  have hH0MF : H0 ≤ MF := by
    exact hH0H
  have hMFM : MF ≤ M := by
    rcases hPDef.1.1 with ⟨hMFM, _hMFnorm, _hMFnil, _hMFhall⟩
    exact hMFM
  have hH0normMF : (H0.subgroupOf MF).Normal := by
    have hMnormH0 : M ≤ Subgroup.normalizer (H0 : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hH0normM.1).1 hH0normM.2
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hH0MF).2
      (hMFM.trans hMnormH0)
  have hH0ltMF : H0 < MF := by
    have hH0_ne_MF : H0 ≠ MF := by
      intro hEq
      exact (ne_of_lt hchief.lt) (by simp [hEq])
    exact lt_of_le_of_ne hH0H hH0_ne_MF
  refine ⟨hH0MF, hMFM, hH0normM.2, hH0normMF, hH0ltMF, ?_, ?_⟩
  · rcases hquot with ⟨_hH0normH, _hnontriv, hElem⟩
    exact ⟨hH0normMF, hElem⟩
  · intro htypeIIIIV
    refine ⟨hpW2.symm, ?_, ?_⟩
    · exact hchief
    · intro hcentral
      exact hcomm
        (theorem_11_commutator_le_of_quotientCentralizedBy MF MF U H0 rfl hcentral)

/-- The Type `P` data in `(11.2)` expose the `M_F` subgroup package. -/
private theorem theorem_11_MFSubgroup_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section16MFSubgroup M MF := by
  intro h11
  exact (theorem_11_typePDefinitionData_of_hypothesis
    M MF H U C H0 W1 W2 S τ p q h11).1

/-- Hypothesis `(11.2)` should make the internal derived subgroup solvable
from the Type III/IV structure, without adding a public `[IsMinCE G]`
assumption to `(11.3)`. -/
private theorem theorem_11_3_derivedSubgroup_solvable_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
        Group.IsSolvable (derivedSubgroup M) := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hAmbSolv : Group.IsSolvable (ambientDerivedSubgroup M) :=
    theorem_11_3_ambientDerived_solvable_of_typePDefinitionData M MF U W1 W2 hPDef
  let e : derivedSubgroup M ≃* ambientDerivedSubgroup M :=
    Subgroup.equivMapOfInjective (f := M.subtype) (derivedSubgroup M) M.subtype_injective
  let _ : Group.IsSolvable (ambientDerivedSubgroup M) := hAmbSolv
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

/-- Hypothesis `(11.2)` supplies PF `(6.1)` for `K = M'` and the full family `S`. -/
private theorem theorem_11_3_sixOneData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ := by
  intro h11
  have h11' := h11
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  rcases h10 with
    ⟨_hMmax, _htype10, hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46,
      _hNotation10, h52⟩
  refine ⟨h52, inferInstance, ?_, ?_⟩
  · exact theorem_11_3_derivedSubgroup_solvable_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11'
  · dsimp [Section6.inducedKernelFamily, Section10.derivedInducedFamily] at hderived ⊢
    refine ⟨bot_le, ?_⟩
    intro χ
    constructor
    · intro hχ
      rcases (hderived χ).mp hχ with ⟨θ, hθirr, hθne, rfl⟩
      refine ⟨θ, hθirr, ?_, hθne, rfl⟩
      intro a
      have haMmem : ((a : _root_.commutator M) : M) ∈ (⊥ : Subgroup M) := by
        exact Subgroup.mem_subgroupOf.mp a.property
      have haM : ((a : _root_.commutator M) : M) = 1 := Subgroup.mem_bot.mp haMmem
      have haK : (a : _root_.commutator M) = 1 := Subtype.ext haM
      rw [haK]
      rfl
    · rintro ⟨θ, hθirr, _hker, hθne, rfl⟩
      exact (hderived _).mpr ⟨θ, hθirr, hθne, rfl⟩

/-- The part of the concrete `(6.3)` package that is not just order,
monotonicity, or the already-extracted PF `(6.1)` data after the source
substitution in `(11.3)`. -/
private def theorem_11_3_sixThreeCoreData
    {G : Type u}
    [Group G]
    [Finite G]
    (M H C H0 : Subgroup G) : Prop :=
  let K : Subgroup M := derivedSubgroup M
  let H0C : Subgroup M := (H0 ⊔ C).subgroupOf M
  let HC : Subgroup M := (H ⊔ C).subgroupOf M
  H0C.Normal ∧
    HC.Normal ∧
    H0C.relIndex HC > 4 * (K.relIndex (⊤ : Subgroup M)) ^ 2 + 1

/-- A subgroup of the ambient derived subgroup becomes a subgroup of the
internal derived subgroup after transporting to `M`. -/
private theorem theorem_11_3_subgroupOf_le_derivedSubgroup_of_le_ambientDerived
    {G : Type u}
    [Group G]
    (M A : Subgroup G) :
    A ≤ ambientDerivedSubgroup M →
      A.subgroupOf M ≤ derivedSubgroup M := by
  intro hA x hx
  have hxD : ((x : M) : G) ∈ ambientDerivedSubgroup M :=
    hA (Subgroup.mem_subgroupOf.mp hx)
  rw [ambientDerivedSubgroup, Subgroup.mem_map] at hxD
  rcases hxD with ⟨y, hy, hyx⟩
  have hxy : x = y := Subtype.ext (show (x : G) = (y : G) from hyx.symm)
  simpa [hxy] using hy

/-- Hypothesis `(11.2)` supplies the substituted containment `HC ≤ M'`. -/
private theorem theorem_11_3_HC_subgroupOf_le_derivedSubgroup_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (H ⊔ C).subgroupOf M ≤ derivedSubgroup M := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, hHleD, hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  have hHC_le_D : H ⊔ C ≤ ambientDerivedSubgroup M :=
    sup_le hHleD (hC_le_U.trans hUleD)
  exact theorem_11_3_subgroupOf_le_derivedSubgroup_of_le_ambientDerived M (H ⊔ C)
    hHC_le_D

/-- Hypothesis `(11.2)` gives the ambient containment `H ≤ M`. -/
private theorem theorem_11_3_H_le_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H ≤ M := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
  exact hHleD.trans (section15_ambientDerived_le (M := M))

/-- Hypothesis `(11.2)` gives the ambient containment `U ≤ M`. -/
private theorem theorem_11_3_U_le_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      U ≤ M := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
  exact hUleD.trans (section15_ambientDerived_le (M := M))

/-- Hypothesis `(11.2)` gives the ambient containment `C ≤ M`. -/
private theorem theorem_11_3_C_le_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      C ≤ M := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  exact hC_le_U.trans (hUleD.trans (section15_ambientDerived_le (M := M)))

/-- Hypothesis `(11.2)` gives the ambient containment `W1 ≤ M`. -/
private theorem theorem_11_3_W1_le_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      W1 ≤ M := by
  intro h11
  rcases h11 with ⟨h10, _⟩
  exact h10.2.2.2.1

/-- If a subgroup normalizes both ambient factors, it normalizes the centralizer
inside one factor. This is the local normalizer calculation needed for
`C = C_U(H)`. -/
private theorem theorem_11_3_subgroupCentralizerIn_le_normalizer_of_le_normalizers
    {G : Type u}
    [Group G]
    (N E A : Subgroup G) :
    N ≤ Subgroup.normalizer (E : Set G) →
      N ≤ Subgroup.normalizer (A : Set G) →
        N ≤ Subgroup.normalizer ((subgroupCentralizerIn E A : Subgroup G) : Set G) := by
  intro hNE hNA n hn
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rcases hx with ⟨hxE, hxCent⟩
    refine ⟨?_, ?_⟩
    · exact ((Subgroup.mem_normalizer_iff.mp (hNE hn) x).1 hxE)
    · change n * x * n⁻¹ ∈ Subgroup.centralizer (A : Set G)
      rw [Subgroup.mem_centralizer_iff]
      intro a haA
      have hnA : n ∈ Subgroup.normalizer (A : Set G) := hNA hn
      have hninvA : n⁻¹ ∈ Subgroup.normalizer (A : Set G) :=
        (Subgroup.normalizer (A : Set G)).inv_mem hnA
      have ha' : n⁻¹ * a * n ∈ A := by
        simpa using ((Subgroup.mem_normalizer_iff.mp hninvA a).1 haA)
      have hxCent' : x ∈ Subgroup.centralizer (A : Set G) := hxCent
      have hcomm := (Subgroup.mem_centralizer_iff.mp hxCent') _ ha'
      calc
        a * (n * x * n⁻¹) = n * ((n⁻¹ * a * n) * x) * n⁻¹ := by group
        _ = n * (x * (n⁻¹ * a * n)) * n⁻¹ := by rw [hcomm]
        _ = (n * x * n⁻¹) * a := by group
  · intro hx
    rcases hx with ⟨hxE, hxCent⟩
    refine ⟨?_, ?_⟩
    · exact ((Subgroup.mem_normalizer_iff.mp (hNE hn) x).2 hxE)
    · change x ∈ Subgroup.centralizer (A : Set G)
      rw [Subgroup.mem_centralizer_iff]
      intro a haA
      have hnA : n ∈ Subgroup.normalizer (A : Set G) := hNA hn
      have ha' : n * a * n⁻¹ ∈ A :=
        ((Subgroup.mem_normalizer_iff.mp hnA a).1 haA)
      have hxCent' : n * x * n⁻¹ ∈ Subgroup.centralizer (A : Set G) := hxCent
      have hcomm := (Subgroup.mem_centralizer_iff.mp hxCent') _ ha'
      calc
        a * x = n⁻¹ * ((n * a * n⁻¹) * (n * x * n⁻¹)) * n := by group
        _ = n⁻¹ * ((n * x * n⁻¹) * (n * a * n⁻¹)) * n := by rw [hcomm]
        _ = x * a := by group

/-- In the source situation `C = C_U(H)`, the subgroup `H` normalizes `C`
because `C` centralizes `H`. -/
private theorem theorem_11_3_H_le_normalizer_C_of_eq
    {G : Type u}
    [Group G]
    (H U C : Subgroup G) :
    C = subgroupCentralizerIn U H →
      H ≤ Subgroup.normalizer (C : Set G) := by
  intro hCeq
  subst C
  have hC_le_centH : subgroupCentralizerIn U H ≤ Subgroup.centralizer (H : Set G) :=
    inf_le_right
  have hH_le_centC : H ≤ Subgroup.centralizer ((subgroupCentralizerIn U H : Subgroup G) : Set G) :=
    Subgroup.le_centralizer_iff.mpr hC_le_centH
  exact hH_le_centC.trans (centralizer_le_normalizer (subgroupCentralizerIn U H))

/-- If `H` is normal in `M` and `U ≤ M`, then `U` normalizes
`C = C_U(H)`. -/
private theorem theorem_11_3_U_le_normalizer_C_of_eq
    {G : Type u}
    [Group G]
    (M H U C : Subgroup G) :
    H ≤ M →
      U ≤ M →
        (H.subgroupOf M).Normal →
          C = subgroupCentralizerIn U H →
            U ≤ Subgroup.normalizer (C : Set G) := by
  intro hHM hUM hHnorm hCeq
  have hM_norm_H : M ≤ Subgroup.normalizer (H : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hHM).mp hHnorm
  have hU_norm_H : U ≤ Subgroup.normalizer (H : Set G) := hUM.trans hM_norm_H
  have hU_norm_C :
      U ≤ Subgroup.normalizer ((subgroupCentralizerIn U H : Subgroup G) : Set G) :=
    theorem_11_3_subgroupCentralizerIn_le_normalizer_of_le_normalizers
      U U H Subgroup.le_normalizer hU_norm_H
  simpa [hCeq] using hU_norm_C

/-- If `W1` normalizes `U` and lies in `M`, then it normalizes
`C = C_U(H)` because `H` is normal in `M`. -/
private theorem theorem_11_3_W1_le_normalizer_C_of_eq
    {G : Type u}
    [Group G]
    (M H U C W1 : Subgroup G) :
    H ≤ M →
      W1 ≤ M →
        W1 ≤ subgroupNormalizerIn M (U : Set G) →
          (H.subgroupOf M).Normal →
            C = subgroupCentralizerIn U H →
              W1 ≤ Subgroup.normalizer (C : Set G) := by
  intro hHM hW1M hW1normU hHnorm hCeq
  have hM_norm_H : M ≤ Subgroup.normalizer (H : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hHM).mp hHnorm
  have hW1_norm_H : W1 ≤ Subgroup.normalizer (H : Set G) := hW1M.trans hM_norm_H
  have hW1_norm_U : W1 ≤ Subgroup.normalizer (U : Set G) :=
    hW1normU.trans (subgroupNormalizerIn_le_normalizer M (U : Set G))
  have hW1_norm_C :
      W1 ≤ Subgroup.normalizer ((subgroupCentralizerIn U H : Subgroup G) : Set G) :=
    theorem_11_3_subgroupCentralizerIn_le_normalizer_of_le_normalizers
      W1 U H hW1_norm_U hW1_norm_H
  simpa [hCeq] using hW1_norm_C

/-- If the source decomposition writes `M` as generated by the three factors
that normalize `C`, then `C` is normal in `M`. -/
private theorem theorem_11_3_C_normal_subgroupOf_of_sup_eq
    {G : Type u}
    [Group G]
    (M H U C W1 : Subgroup G) :
    C ≤ M →
      M = (H ⊔ U) ⊔ W1 →
        H ≤ Subgroup.normalizer (C : Set G) →
          U ≤ Subgroup.normalizer (C : Set G) →
            W1 ≤ Subgroup.normalizer (C : Set G) →
              (C.subgroupOf M).Normal := by
  intro hCM hM_eq hHnormC hUnormC hW1normC
  have hM_norm_C : M ≤ Subgroup.normalizer (C : Set G) := by
    rw [hM_eq]
    exact sup_le (sup_le hHnormC hUnormC) hW1normC
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hCM).mpr hM_norm_C

/-- Once the source setup proves `C ⊲ M`, the two normality fields needed for
the substituted PF `(6.3)` package follow formally from the normality of `H0`
and `H` in `M`. -/
private theorem theorem_11_3_core_normalities_of_C_normal
    {G : Type u}
    [Group G]
    (M H C H0 : Subgroup G) :
    H0 ≤ M →
      H ≤ M →
        C ≤ M →
          (H0.subgroupOf M).Normal →
            (H.subgroupOf M).Normal →
              (C.subgroupOf M).Normal →
                ((H0 ⊔ C).subgroupOf M).Normal ∧
                  ((H ⊔ C).subgroupOf M).Normal := by
  intro hH0M hHM hCM hH0norm hHnorm hCnorm
  constructor
  · rw [Subgroup.subgroupOf_sup hH0M hCM]
    have : (H0.subgroupOf M).Normal := hH0norm
    have : (C.subgroupOf M).Normal := hCnorm
    infer_instance
  · rw [Subgroup.subgroupOf_sup hHM hCM]
    have : (H.subgroupOf M).Normal := hHnorm
    have : (C.subgroupOf M).Normal := hCnorm
    infer_instance

/-- The Type `P` component of Hypothesis `(11.2)` gives that `W1`
normalizes `U` inside `M`. -/
private theorem theorem_11_3_W1_le_subgroupNormalizer_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      W1 ≤ subgroupNormalizerIn M (U : Set G) := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, hW1normU,
      _hcompDU, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  exact hW1normU

/-- Hypothesis `(11.2)` gives the source decomposition of `M'` as `HU`. -/
private theorem theorem_11_3_ambientDerived_eq_H_sup_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup M = H ⊔ U := by
  intro h11
  rcases h11 with ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H,
    _hH0normM, _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hModd⟩
  subst H
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, _hW1normU,
      hcomp, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  exact hcomp.2.2.1

/-- Hypothesis `(11.2)` gives the disjointness of the two factors `H` and
`C = C_U(H)`, since `C ≤ U` and `H` complements `U` in `M'`. -/
private theorem theorem_11_3_H_disjoint_C_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Disjoint H C := by
  intro h11
  have h11' := h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hModd⟩
  subst H
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, _hW1normU,
      hcomp, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  rw [Subgroup.disjoint_def]
  intro x hxMF hxC
  exact Subgroup.disjoint_def.mp hcomp.2.2.2 hxMF (hC_le_U hxC)

/-- The Type `P` source data include the outer decomposition used in
Definition `(8.4)`. -/
private theorem theorem_11_3_ambientDerived_sup_W1_eq_M_of_typePDefinitionData
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U W1 W2 : Subgroup G) :
    Section8.typePDefinitionData M MF U W1 W2 →
      M = ambientDerivedSubgroup M ⊔ W1 := by
  intro hPDef
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, hcompMW1, _hUleD, _hUnil, _hW1normU,
      _hcompDU, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  exact hcompMW1.2.2.1

/-- Hypothesis `(11.2)` gives the source decomposition of `M` as `(H U) W₁`. -/
private theorem theorem_11_3_M_eq_HU_sup_W1_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      M = (H ⊔ U) ⊔ W1 := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hMDW1 : M = ambientDerivedSubgroup M ⊔ W1 :=
    theorem_11_3_ambientDerived_sup_W1_eq_M_of_typePDefinitionData M MF U W1 W2 hPDef
  have hDHU : ambientDerivedSubgroup M = H ⊔ U :=
    theorem_11_3_ambientDerived_eq_H_sup_U_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  simpa [hDHU] using hMDW1

/-- Hypothesis `(11.2)` proves that `C = C_U(H)` is normal in `M`. -/
private theorem theorem_11_3_C_normal_subgroupOf_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (C.subgroupOf M).Normal := by
  intro h11
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hModd⟩
  have h11' :
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q := by
    exact ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hModd⟩
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hUM : U ≤ M :=
    theorem_11_3_U_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hW1M : W1 ≤ M :=
    theorem_11_3_W1_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hW1normU : W1 ≤ subgroupNormalizerIn M (U : Set G) :=
    theorem_11_3_W1_le_subgroupNormalizer_U_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11'
  have hHnormM : (H.subgroupOf M).Normal := by
    subst H
    exact hPDef.1.1.2.1
  have hM_eq : M = (H ⊔ U) ⊔ W1 :=
    theorem_11_3_M_eq_HU_sup_W1_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hHnormC : H ≤ Subgroup.normalizer (C : Set G) :=
    theorem_11_3_H_le_normalizer_C_of_eq H U C hCeq
  have hUnormC : U ≤ Subgroup.normalizer (C : Set G) :=
    theorem_11_3_U_le_normalizer_C_of_eq M H U C hHM hUM hHnormM hCeq
  have hW1normC : W1 ≤ Subgroup.normalizer (C : Set G) :=
    theorem_11_3_W1_le_normalizer_C_of_eq M H U C W1 hHM hW1M hW1normU
      hHnormM hCeq
  exact theorem_11_3_C_normal_subgroupOf_of_sup_eq M H U C W1 hCM hM_eq hHnormC
    hUnormC hW1normC

/-- Hypothesis `(11.2)` supplies the two normality fields required in the
source-substituted PF `(6.3)` package. -/
private theorem theorem_11_3_core_normalities_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ((H0 ⊔ C).subgroupOf M).Normal ∧
        ((H ⊔ C).subgroupOf M).Normal := by
  intro h11
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hModd⟩
  have h11' :
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q := by
    exact ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hModd⟩
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hHnormM : (H.subgroupOf M).Normal := by
    subst H
    exact hPDef.1.1.2.1
  have hCnormM : (C.subgroupOf M).Normal :=
    theorem_11_3_C_normal_subgroupOf_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  exact theorem_11_3_core_normalities_of_C_normal M H C H0 hH0normM.1 hHM hCM
    hH0normM.2 hHnormM hCnormM

/-- Under Hypothesis `(11.2)`, `H = M_F` is normal in `M`. -/
private theorem theorem_11_3_H_normal_subgroupOf_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (H.subgroupOf M).Normal := by
  intro h11
  have hMF : section16MFSubgroup M MF :=
    theorem_11_MFSubgroup_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases h11 with ⟨_h10, hHMF, _⟩
  subst H
  exact hMF.1.2.1

/-- Under Hypothesis `(11.2)`, `H = M_F` is nilpotent. -/
private theorem theorem_11_3_H_nilpotent_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Group.IsNilpotent H := by
  intro h11
  have hMF : section16MFSubgroup M MF :=
    theorem_11_MFSubgroup_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases h11 with ⟨_h10, hHMF, _⟩
  subst H
  exact hMF.1.2.2.1

/-- Under Hypothesis `(11.2)`, `HC` lies in the Fitting subgroup of `M`. -/
private theorem theorem_11_3_HC_le_fitting_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H ⊔ C ≤ section8FittingSubgroup M := by
  intro h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hModd⟩
  subst H
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, _hW1normU,
      hcomp, _hMFnotCyc, _hSecond, hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  let D : Subgroup G := ambientDerivedSubgroup M
  have hDleM : D ≤ M := by
    simpa [D] using section15_ambientDerived_le (G := G) (M := M)
  rcases hcomp with ⟨_hMFleD, hUleD, _hD_eq, _hdisj⟩
  have hC_le_centM : C ≤ subgroupCentralizerIn M MF := by
    rw [hCeq]
    intro x hx
    rcases hx with ⟨hxU, hxcent⟩
    exact ⟨hDleM (hUleD hxU), hxcent⟩
  rw [← hfit_eq]
  exact sup_le_sup le_rfl hC_le_centM

/-- Under Hypothesis `(11.2)`, the subgroup `HC`, transported to `M`, is
nilpotent because it lies in the Fitting subgroup of `M`. -/
private theorem theorem_11_3_HC_nilpotent_subgroupOf_M_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Group.IsNilpotent ((H ⊔ C).subgroupOf M) := by
  intro h11
  have hHC_le_F : H ⊔ C ≤ section8FittingSubgroup M :=
    theorem_11_3_HC_le_fitting_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHC_le_M : H ⊔ C ≤ M := hHC_le_F.trans (section8FittingSubgroup_le M)
  let F : Subgroup G := section8FittingSubgroup M
  have hHCsubF_nil : Group.IsNilpotent ((H ⊔ C).subgroupOf F) := by
    have : Group.IsNilpotent F := section8FittingSubgroup_isNilpotent M
    infer_instance
  let eF : ((H ⊔ C).subgroupOf F) ≃* ↥(H ⊔ C) :=
    Subgroup.subgroupOfEquivOfLe hHC_le_F
  let eM : ((H ⊔ C).subgroupOf M) ≃* ↥(H ⊔ C) :=
    Subgroup.subgroupOfEquivOfLe hHC_le_M
  have : Group.IsNilpotent ((H ⊔ C).subgroupOf F) := hHCsubF_nil
  exact Group.nilpotent_of_mulEquiv (eF.trans eM.symm)

/-- Hypothesis `(11.2)` includes the containment `H₀ ≤ H`. -/
private theorem theorem_11_3_H0_le_H_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≤ H := by
  rintro ⟨_, _, _, _, _, _, hH0H, _⟩
  exact hH0H

/-- The substituted subgroups satisfy `H₀C ≤ HC` because `H₀ ≤ H`. -/
private theorem theorem_11_3_H0C_subgroupOf_le_HC_subgroupOf
    {G : Type u}
    [Group G]
    (M H C H0 : Subgroup G)
    (hH0H : H0 ≤ H) :
    (H0 ⊔ C).subgroupOf M ≤ (H ⊔ C).subgroupOf M := by
  exact Subgroup.subgroupOf_mono M (sup_le_sup hH0H le_rfl)

/-- The concrete subgroup-of-`M` relIndex in PF `(6.3.c)` is the quotient
cardinality `|H/H₀|`. -/
private theorem theorem_11_3_relIndex_subgroupOf_eq_quotient_card_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    [(H0.subgroupOf H).Normal] :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ((H0 ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M) =
        Nat.card (H ⧸ H0.subgroupOf H) := by
  intro h11
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHC_M : H ⊔ C ≤ M := sup_le hHM hCM
  have hH0H : H0 ≤ H :=
    theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hdisj : Disjoint H C :=
    theorem_11_3_H_disjoint_C_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHnormC : H ≤ Subgroup.normalizer (C : Set G) := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
    exact theorem_11_3_H_le_normalizer_C_of_eq H U C hCeq
  calc
    ((H0 ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M)
        = (H0 ⊔ C).relIndex (H ⊔ C) := by
          exact Subgroup.relIndex_subgroupOf (H := H0 ⊔ C) (K := H ⊔ C) (L := M) hHC_M
    _ = Nat.card (H ⧸ H0.subgroupOf H) :=
          theorem_11_3_relIndex_sup_eq_quotient_card H C H0 hH0H hdisj hHnormC

/-- Hypothesis `(11.2)` identifies the right-side PF `(6.3.c)` index with
`q = |W₁|`. -/
private theorem theorem_11_3_derived_relIndex_top_eq_q_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (derivedSubgroup M).relIndex (⊤ : Subgroup M) = q := by
  intro h11
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef⟩
  have hidx : (derivedSubgroup M).index = Nat.card W1 :=
    Section10.derivedSubgroup_index_eq_card_W1_of_hypothesis_10_1_supported_data h10
  rw [Subgroup.relIndex_top_right]
  exact hidx.trans hqW1.symm

/-- The prime/odd/distinct arithmetic hypotheses needed to apply PF `(11.1)`
in the final PF `(6.3.c)` bound. -/
private theorem theorem_11_3_arithmetic_data_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Nat.Prime p ∧ Nat.Prime q ∧ Odd p ∧ Odd q ∧ p ≠ q := by
  intro h11
  have h11' := h11
  rcases h11 with
    ⟨h10, _hHMF, htype11, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      hp, _hquot, _hchief, _hcomm, hpW2, hqW1, hPDef, _hModd⟩
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, hW1hall, hcompMW1, _hUleD, _hUnil, _hW1normU,
      _hcompDU, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, hW2leInf,
      _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
  let D : Subgroup G := ambientDerivedSubgroup M
  have hDleM : D ≤ M := by
    simpa [D] using section15_ambientDerived_le (G := G) (M := M)
  have hDnormalM : (D.subgroupOf M).Normal := by
    simpa [D] using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
  have hDnormalInM : section10NormalIn D M := ⟨hDleM, hDnormalM⟩
  have hDcompW1 : (D.subgroupOf M).IsComplement' (W1.subgroupOf M) :=
    theorem_11_3_complementIn_left_normal_isComplement'
      (D := M) (K := D) (L := W1)
      (by simpa [D] using hcompMW1) hDnormalInM
  have hW1card : (ambientDerivedSubgroup M).relIndex M = Nat.card W1 := by
    change (D.subgroupOf M).index = Nat.card W1
    rw [hDcompW1.symm.index_eq_card]
    exact rankThree_card_subgroupOf_eq W1 M hcompMW1.2.1
  have hDhall : IsHallSubgroup (subgroupPrimeSet D) (D.subgroupOf M) :=
    theorem_11_3_complementIn_left_isHall_of_right_hall
      (D := M) (K := D) (L := W1)
      (by simpa [D] using hcompMW1) hDnormalInM hW1hall
  have hqprime : Nat.Prime q := by
    rcases htype11 with hIII | hIV
    · rcases hIII with ⟨V', W1', W2', hcommon', hextra', _hVcomm, _hnormV⟩
      rcases hcommon' with
        ⟨_hDhall', _hMFleD', _hcomp', _hUnil', _hW1normU', _hW1cyc', hW1card',
          _hMFnotCyc', _hSecond', _hfit_eq', _hfit_leD', _hW2le', _hW2ne',
          _hW2cyc', _hcentW1', _hW0norm', _hT6'⟩
      rcases hextra'.1 with ⟨q', hq'card⟩
      have hqeq : q = q'.val := by
        calc
          q = Nat.card W1 := hqW1
          _ = (ambientDerivedSubgroup M).relIndex M := hW1card.symm
          _ = Nat.card W1' := hW1card'.symm
          _ = q'.val := hq'card
      simpa [hqeq] using q'.2
    · rcases hIV with ⟨V', W1', W2', hcommon', hextra', _hVnotcomm, _hnormV⟩
      rcases hcommon' with
        ⟨_hDhall', _hMFleD', _hcomp', _hUnil', _hW1normU', _hW1cyc', hW1card',
          _hMFnotCyc', _hSecond', _hfit_eq', _hfit_leD', _hW2le', _hW2ne',
          _hW2cyc', _hcentW1', _hW0norm', _hT6'⟩
      rcases hextra'.1 with ⟨q', hq'card⟩
      have hqeq : q = q'.val := by
        calc
          q = Nat.card W1 := hqW1
          _ = (ambientDerivedSubgroup M).relIndex M := hW1card.symm
          _ = Nat.card W1' := hW1card'.symm
          _ = q'.val := hq'card
      simpa [hqeq] using q'.2
  have hoddCards : Odd (Nat.card W1) ∧ Odd (Nat.card W2) := by
    rcases h10 with
      ⟨_hMmax, _htype10, _hderived, hW1M, hW2M, _hW12M, _hDade, h46,
        _hNotation10, _h52⟩
    rcases h46 with ⟨A, h46A⟩
    rcases h46A.1 with
      ⟨_hsemi, _hhallW1, _hW1cyc4, _hW1neOne, _hW2cyc4, _hW2neOne,
        _hcent, _hW1W, _hW2W, _hdirect, hoddW⟩
    let W : Subgroup M := (W1 ⊔ W2).subgroupOf M
    have hW1sub_le_W : W1.subgroupOf M ≤ W := by
      dsimp [W]
      exact Subgroup.subgroupOf_mono M le_sup_left
    have hW2sub_le_W : W2.subgroupOf M ≤ W := by
      dsimp [W]
      exact Subgroup.subgroupOf_mono M le_sup_right
    have hW1oddSub : Odd (Nat.card (W1.subgroupOf M)) :=
      Odd.of_dvd_nat hoddW (Subgroup.card_dvd_of_le hW1sub_le_W)
    have hW2oddSub : Odd (Nat.card (W2.subgroupOf M)) :=
      Odd.of_dvd_nat hoddW (Subgroup.card_dvd_of_le hW2sub_le_W)
    have hW1cardSub : Nat.card (W1.subgroupOf M) = Nat.card W1 :=
      rankThree_card_subgroupOf_eq W1 M hW1M
    have hW2cardSub : Nat.card (W2.subgroupOf M) = Nat.card W2 :=
      rankThree_card_subgroupOf_eq W2 M hW2M
    rw [hW1cardSub] at hW1oddSub
    rw [hW2cardSub] at hW2oddSub
    exact ⟨hW1oddSub, hW2oddSub⟩
  have hpodd : Odd p := by
    simpa [hpW2] using hoddCards.2
  have hqodd : Odd q := by
    simpa [hqW1] using hoddCards.1
  have hpne : p ≠ q := by
    intro hpq
    have hDcardSub : Nat.card (D.subgroupOf M) = Nat.card D :=
      rankThree_card_subgroupOf_eq D M hDleM
    have hp_dvd_D : p ∣ Nat.card (D.subgroupOf M) := by
      have hW2leD : W2 ≤ D := by
        intro x hx
        have hxSecond : x ∈ section16SecondDerivedSubgroup M := (hW2leInf hx).2
        dsimp [D, section16SecondDerivedSubgroup] at hxSecond ⊢
        exact section15_ambientDerived_le hxSecond
      have hW2dvdD : Nat.card W2 ∣ Nat.card D :=
        Subgroup.card_dvd_of_le hW2leD
      rw [hDcardSub, hpW2]
      exact hW2dvdD
    have hidx : (D.subgroupOf M).index = Nat.card W1 := by
      change ((ambientDerivedSubgroup M).subgroupOf M).index = Nat.card W1
      simpa [Subgroup.relIndex, section15_ambientDerived_subgroupOf_eq]
        using hW1card
    have hp_dvd_index : p ∣ (D.subgroupOf M).index := by
      rw [hidx, ← hqW1, ← hpq]
    have hp_one : p = 1 :=
      Nat.eq_one_of_dvd_coprimes hDhall.card_coprime_index hp_dvd_D hp_dvd_index
    exact hp.ne_one hp_one
  exact ⟨hp, hqprime, hpodd, hqodd, hpne⟩

/-- Hypothesis `(11.2)` identifies `C = C_U(H)`, so every element of `C`
centralizes the quotient `MF/H0` after rewriting `H = MF`. This is only the
weak centralization half of the PF `(9.5)` quotient-centralizer setup. -/
private theorem theorem_11_quotientCentralizedBy_C_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.quotientCentralizedBy MF H0 C := by
  intro h11 x hxC h hhMF
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  have hxC' : x ∈ subgroupCentralizerIn U H := by
    simpa [hCeq] using hxC
  have hxCentH : x ∈ Subgroup.centralizer (H : Set G) := by
    have hxParts : x ∈ U ∧ x ∈ Subgroup.centralizer (H : Set G) := by
      simpa [subgroupCentralizerIn] using hxC'
    exact hxParts.2
  have hhH : h ∈ H := by
    simpa [hHMF] using hhMF
  have hcomm : ⁅x, h⁆ = 1 :=
    (commutatorElement_eq_one_iff_mul_comm (g₁ := x) (g₂ := h)).mpr
      (Subgroup.mem_centralizer_iff.mp hxCentH h hhH).symm
  rw [hcomm]
  exact H0.one_mem

/-- Hypothesis `(11.2)` supplies the normal quotient `U/C` and hence the
cardinality package used in PF `(9.5)`. -/
private theorem theorem_11_quotientBarUCardinality_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ∃ u : ℕ, Section9.quotientBarUCardinality U C u := by
  intro h11
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  have h11' : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q := by
    exact ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  have hU_le_M : U ≤ M :=
    theorem_11_3_U_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hC_norm_M : (C.subgroupOf M).Normal :=
    theorem_11_3_C_normal_subgroupOf_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hM_le_norm_C : M ≤ Subgroup.normalizer (C : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer
      (theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11')).1
      hC_norm_M
  have hC_norm_U : (C.subgroupOf U).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hC_le_U).2
      (hU_le_M.trans hM_le_norm_C)
  refine ⟨Nat.card (U ⧸ C.subgroupOf U), hC_le_U, ?_⟩
  exact ⟨hC_norm_U, rfl⟩

private theorem theorem_11_quotientBarUCardinality_eq_card_div
    {G : Type u}
    [Group G]
    [Finite G]
    (U C : Subgroup G)
    (u : ℕ) :
    Section9.quotientBarUCardinality U C u →
      u = Nat.card U / Nat.card C := by
  intro hBarU
  rcases hBarU with ⟨hCU, hnormal, hcard⟩
  let : (C.subgroupOf U).Normal := hnormal
  have hCsub_card : Nat.card (C.subgroupOf U) = Nat.card C :=
    rankThree_card_subgroupOf_eq C U hCU
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (s := C.subgroupOf U)
  rw [hcard, hCsub_card] at hmul
  rw [hmul, Nat.mul_comm u (Nat.card C), Nat.mul_div_right _ Nat.card_pos]

/-- An alternating multiplicative pairing vanishes on a cyclic subgroup. -/
private theorem theorem_11_7_pairing_eq_one_on_cyclic_subgroup
    {A B : Type*}
    [Group A]
    [Group B]
    (pairing : A → A → B)
    (hmulLeft : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (hmulRight : ∀ a b c : A, pairing a (b * c) = pairing a b * pairing a c)
    (hself : ∀ a : A, pairing a a = 1)
    (Q : Subgroup A)
    (hQcyc : IsCyclic Q)
    {x y : A}
    (hx : x ∈ Q)
    (hy : y ∈ Q) :
    pairing x y = 1 := by
  have honeLeft : ∀ y : A, pairing 1 y = 1 := by
    intro y
    have h := hmulLeft 1 1 y
    simpa using (congrArg (fun z => (pairing 1 y)⁻¹ * z) h).symm
  have honeRight : ∀ x : A, pairing x 1 = 1 := by
    intro x
    have h := hmulRight x 1 1
    simpa using (congrArg (fun z => (pairing x 1)⁻¹ * z) h).symm
  let leftHom (z : A) : A →* B :=
    { toFun := fun t => pairing t z
      map_one' := honeLeft z
      map_mul' := fun a b => hmulLeft a b z }
  let rightHom (z : A) : A →* B :=
    { toFun := fun t => pairing z t
      map_one' := honeRight z
      map_mul' := hmulRight z }
  let : IsCyclic Q := hQcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  rcases Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩) with ⟨m, hm⟩
  rcases Subgroup.mem_zpowers_iff.mp (hg ⟨y, hy⟩) with ⟨n, hn⟩
  have hxpow : x = (g : A) ^ m := by
    simpa using congrArg Subtype.val hm.symm
  have hypow : y = (g : A) ^ n := by
    simpa using congrArg Subtype.val hn.symm
  rw [hxpow, hypow]
  change leftHom ((g : A) ^ n) ((g : A) ^ m) = 1
  rw [map_zpow]
  change (rightHom (g : A) ((g : A) ^ n)) ^ m = 1
  rw [map_zpow]
  simp [rightHom, hself]

/-- Once pairings between distinct cyclic components vanish, multiplicativity
and generation by the components give pointwise vanishing. -/
private theorem theorem_11_7_pairing_component_vanish_of_cross
    {A B ι : Type*}
    [Group A]
    [Group B]
    (pairing : A → A → B)
    (hmulLeft : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (hmulRight : ∀ a b c : A, pairing a (b * c) = pairing a b * pairing a c)
    (hself : ∀ a : A, pairing a a = 1)
    (components : ι → Subgroup A)
    (hcomponentsTop : iSup components = ⊤)
    (hcyclic : ∀ i, IsCyclic (components i))
    (hcross : ∀ i j, i ≠ j → ∀ x, x ∈ components i →
      ∀ y, y ∈ components j → pairing x y = 1) :
    ∀ i, ∀ x, x ∈ components i → ∀ y, pairing x y = 1 := by
  intro i x hx
  let K : Subgroup A :=
    { carrier := {y | pairing x y = 1}
      one_mem' := by
        have h := hmulRight x 1 1
        simpa using (congrArg (fun z => (pairing x 1)⁻¹ * z) h).symm
      mul_mem' := by
        intro y z hy hz
        change pairing x y = 1 at hy
        change pairing x z = 1 at hz
        change pairing x (y * z) = 1
        rw [hmulRight, hy, hz, mul_one]
      inv_mem' := by
        intro y hy
        change pairing x y = 1 at hy
        change pairing x y⁻¹ = 1
        have hone : pairing x 1 = 1 := by
          have h := hmulRight x 1 1
          simpa using (congrArg (fun z => (pairing x 1)⁻¹ * z) h).symm
        have h := hmulRight x y⁻¹ y
        have hprod : pairing x y⁻¹ * pairing x y = 1 := by
          simpa [hone] using h.symm
        simpa [hy] using hprod }
  have hcomponentLe : ∀ j, components j ≤ K := by
    intro j y hy
    change pairing x y = 1
    by_cases hij : i = j
    · subst j
      exact theorem_11_7_pairing_eq_one_on_cyclic_subgroup
        pairing hmulLeft hmulRight hself (components i) (hcyclic i) hx hy
    · exact hcross i j hij x hx y hy
  have htopLe : (⊤ : Subgroup A) ≤ K := by
    rw [← hcomponentsTop]
    exact iSup_le hcomponentLe
  intro y
  exact htopLe (Subgroup.mem_top y)


private theorem theorem_11_7_hom_eq_one_of_odd_action_inversion
    {W X A : Type*}
    [Group W]
    [Finite W]
    [Group X]
    [Finite X]
    [Group A]
    [MulAction W X]
    (hWodd : Odd (Nat.card W))
    (hXodd : Odd (Nat.card X))
    (φ : X →* A)
    (w : W)
    (hinv : ∀ x : X, φ (w • x) = (φ x)⁻¹) :
    ∀ x : X, φ x = 1 := by
  have horderWodd : Odd (orderOf w) :=
    Odd.of_dvd_nat hWodd (orderOf_dvd_natCard w)
  have hselfInv : ∀ x : X, φ x = (φ x)⁻¹ := by
    intro x
    by_cases hwone : orderOf w = 1
    · have hw : w = 1 := orderOf_eq_one_iff.mp hwone
      simpa [hw] using hinv x
    · have horderWgt : 1 < orderOf w := by
        exact lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos w)) (Ne.symm hwone)
      have hcop : Nat.Coprime 2 (orderOf w) :=
        horderWodd.coprime_two_right.symm
      obtain ⟨m, _hmLt, hm⟩ :=
        Nat.exists_mul_mod_eq_one_of_coprime hcop horderWgt
      have hwPow : (w ^ 2) ^ m = w := by
        rw [← pow_mul, ← pow_mod_orderOf, hm, pow_one]
      have hevenInvariant : ∀ n : ℕ, φ ((w ^ 2) ^ n • x) = φ x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ', mul_smul]
            calc
              φ (w ^ 2 • ((w ^ 2) ^ n • x)) =
                  φ ((w ^ 2) ^ n • x) := by
                rw [pow_two, mul_smul, hinv, hinv, inv_inv]
              _ = φ x := ih
      calc
        φ x = φ ((w ^ 2) ^ m • x) := (hevenInvariant m).symm
        _ = φ (w • x) := by rw [hwPow]
        _ = (φ x)⁻¹ := hinv x
  intro x
  have hsquare : (φ x) ^ 2 = 1 := by
    rw [pow_two]
    calc
      φ x * φ x = (φ x)⁻¹ * φ x :=
        congrArg (fun t => t * φ x) (hselfInv x)
      _ = 1 := inv_mul_cancel (φ x)
  have horderDvdTwo : orderOf (φ x) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one hsquare
  have horderDvdX : orderOf (φ x) ∣ Nat.card X :=
    dvd_trans (orderOf_map_dvd φ x) (orderOf_dvd_natCard x)
  have horderOdd : Odd (orderOf (φ x)) :=
    Odd.of_dvd_nat hXodd horderDvdX
  have horderLeTwo : orderOf (φ x) ≤ 2 :=
    Nat.le_of_dvd (by decide) horderDvdTwo
  have horderOne : orderOf (φ x) = 1 := by
    rcases horderOdd with ⟨k, hk⟩
    omega
  exact orderOf_eq_one_iff.mp horderOne

/-- On a cyclic group, an automorphism can be moved from one argument of a
multiplicative bilinear pairing to the other. -/
private theorem theorem_11_7_pairing_cyclic_aut_move
    {Q B : Type*}
    [Group Q]
    [Group B]
    [IsCyclic Q]
    (D : Q → Q → B)
    (hmulLeft : ∀ a b c, D (a * b) c = D a c * D b c)
    (hmulRight : ∀ a b c, D a (b * c) = D a b * D a c)
    (f : MulAut Q)
    (a b : Q) :
    D (f a) b = D a (f b) := by
  have honeLeft : ∀ y : Q, D 1 y = 1 := by
    intro y
    have h := hmulLeft 1 1 y
    simpa using (congrArg (fun z => (D 1 y)⁻¹ * z) h).symm
  have honeRight : ∀ x : Q, D x 1 = 1 := by
    intro x
    have h := hmulRight x 1 1
    simpa using (congrArg (fun z => (D x 1)⁻¹ * z) h).symm
  let leftHom (z : Q) : Q →* B :=
    { toFun := fun t => D t z
      map_one' := honeLeft z
      map_mul' := fun x y => hmulLeft x y z }
  let rightHom (z : Q) : Q →* B :=
    { toFun := fun t => D z t
      map_one' := honeRight z
      map_mul' := hmulRight z }
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have hDpow (r s : ℤ) : D (g ^ r) (g ^ s) = (D g g) ^ (r * s) := by
    change leftHom (g ^ s) (g ^ r) = (D g g) ^ (r * s)
    rw [map_zpow]
    change ((rightHom g) (g ^ s)) ^ r = (D g g) ^ (r * s)
    rw [map_zpow, ← zpow_mul]
    change (D g g) ^ (s * r) = (D g g) ^ (r * s)
    rw [mul_comm]
  rcases Subgroup.mem_zpowers_iff.mp (hg a) with ⟨m, hm⟩
  rcases Subgroup.mem_zpowers_iff.mp (hg b) with ⟨n, hn⟩
  rcases Subgroup.mem_zpowers_iff.mp (hg (f g)) with ⟨k, hk⟩
  rw [← hm, ← hn, map_zpow, map_zpow, ← hk, ← zpow_mul, ← zpow_mul,
    hDpow, hDpow]
  congr 1
  ring

/-- A nonzero multiplicative bilinear pairing between two copies of a cyclic
prime-order group identifies pairing-preserving automorphisms as inverses. -/
private theorem theorem_11_7_pairing_invariant_cyclic_aut_mul_eq_one
    {Q B : Type*}
    [Group Q]
    [Finite Q]
    [Group B]
    [IsCyclic Q]
    (hQprime : Nat.Prime (Nat.card Q))
    (D : Q → Q → B)
    (hmulLeft : ∀ a b c, D (a * b) c = D a c * D b c)
    (hmulRight : ∀ a b c, D a (b * c) = D a b * D a c)
    (hnontriv : ∃ a b, D a b ≠ 1)
    (f g : MulAut Q)
    (hinv : ∀ a b, D (f a) (g b) = D a b) :
    f * g = 1 := by
  let : Fact (Nat.Prime (Nat.card Q)) := ⟨hQprime⟩
  rcases hnontriv with ⟨x0, y0, hxy⟩
  have honeRight : D x0 1 = 1 := by
    have h := hmulRight x0 1 1
    simpa using (congrArg (fun z => (D x0 1)⁻¹ * z) h).symm
  let r : Q →* B :=
    { toFun := fun y => D x0 y
      map_one' := honeRight
      map_mul' := hmulRight x0 }
  have hrker : r.ker = ⊥ := by
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card r.ker with hbot | htop
    · exact hbot
    · exfalso
      apply hxy
      have hyker : y0 ∈ r.ker := by
        rw [htop]
        trivial
      exact MonoidHom.mem_ker.mp hyker
  have hrinj : Function.Injective r := r.ker_eq_bot_iff.mp hrker
  ext b
  apply hrinj
  change D x0 ((f * g) b) = D x0 b
  calc
    D x0 ((f * g) b) = D x0 (f (g b)) := rfl
    _ = D (f x0) (g b) :=
      (theorem_11_7_pairing_cyclic_aut_move
        D hmulLeft hmulRight f x0 (g b)).symm
    _ = D x0 b := hinv x0 b

/-- The factor action stored by PF `(9.7.a)` is right conjugation, hence it is
the inverse of the canonical left quotient action used in PF `(11.7)`. -/
private theorem theorem_11_7_factorAction_apply_eq_inv_smul
    {G : Type*}
    [Group G]
    [Finite G]
    (MF H0 U C : Subgroup G)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
    (hH0inv :
      letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
      IsInvariant U MF (H0.subgroupOf MF))
    (hnormalC : (C.subgroupOf U).Normal)
    (Q : Subgroup (MF ⧸ H0.subgroupOf MF))
    (ρ : (U ⧸ C.subgroupOf U) →* MulAut Q)
    (haction :
      ∀ z : U ⧸ C.subgroupOf U,
        ∀ u : U, QuotientGroup.mk' (C.subgroupOf U) u = z →
          ∃ hconjMF : ∀ h : MF, (u : G)⁻¹ * (h : G) * (u : G) ∈ MF,
            ∀ h : MF, ∀ hhQ : QuotientGroup.mk' (H0.subgroupOf MF) h ∈ Q,
              (ρ z ⟨QuotientGroup.mk' (H0.subgroupOf MF) h, hhQ⟩ :
                  MF ⧸ H0.subgroupOf MF) =
                QuotientGroup.mk' (H0.subgroupOf MF)
                  ⟨(u : G)⁻¹ * (h : G) * (u : G), hconjMF h⟩)
    (z : U ⧸ C.subgroupOf U)
    (u : U)
    (hu : QuotientGroup.mk' (C.subgroupOf U) u = z)
    (a : Q) :
    letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    letI : MulAction.QuotientAction U (H0.subgroupOf MF) :=
      quotientAction_of_isInvariant (A := U) (G := MF)
        (H0.subgroupOf MF) hH0inv
    letI : MulDistribMulAction U (MF ⧸ H0.subgroupOf MF) :=
      quotientMulDistribMulAction (A := U) (G := MF)
        (H0.subgroupOf MF) hH0inv
    (ρ z a : MF ⧸ H0.subgroupOf MF) =
      (u⁻¹ : U) • (a : MF ⧸ H0.subgroupOf MF) := by
  let : (C.subgroupOf U).Normal := hnormalC
  let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
  let : MulAction.QuotientAction U (H0.subgroupOf MF) :=
    quotientAction_of_isInvariant (A := U) (G := MF)
      (H0.subgroupOf MF) hH0inv
  let : MulDistribMulAction U (MF ⧸ H0.subgroupOf MF) :=
    quotientMulDistribMulAction (A := U) (G := MF)
      (H0.subgroupOf MF) hH0inv
  obtain ⟨h, hh⟩ :=
    QuotientGroup.mk'_surjective (H0.subgroupOf MF)
      (a : MF ⧸ H0.subgroupOf MF)
  have hhQ : QuotientGroup.mk' (H0.subgroupOf MF) h ∈ Q := by
    rw [hh]
    exact a.property
  let ah : Q := ⟨QuotientGroup.mk' (H0.subgroupOf MF) h, hhQ⟩
  have hah : ah = a := Subtype.ext hh
  rw [← hah]
  rcases haction z u hu with ⟨hconjMF, hρ⟩
  rw [hρ h hhQ]
  have hsmul_mk :
      (u⁻¹ : U) • QuotientGroup.mk' (H0.subgroupOf MF) h =
        QuotientGroup.mk' (H0.subgroupOf MF) ((u⁻¹ : U) • h) := by
    simpa only [QuotientGroup.mk'_apply] using
      (MulAction.Quotient.smul_mk
        (H := H0.subgroupOf MF) (u⁻¹ : U) h)
  rw [hsmul_mk]
  apply congrArg (QuotientGroup.mk' (H0.subgroupOf MF))
  apply Subtype.ext
  simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]

/-- PF11 case-a pairing-vanishing source input for the early PF `(9.7)` split.
The checked wrapper below gets the numbered case split from PF9; the remaining
book-specific work is only the pairing argument used in PF `(11.7)`. -/
private theorem theorem_11_case_9_7_a_pairingVanishing_source_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C C9 H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.hypothesis_9_2_statement M MF U W1 W2 q →
        (∃ hp : Nat.Primes,
          hp.val = p ∧
            Section9.hoReductionData M MF U W2 H0 hp ∧
            Section9.quotientChiefFactorData_9_6 M MF H0 W1 hp) →
          Section9.quotientBarUCardinality U C9 u →
            Section9.case_9_7_a_data M MF U W1 W2 H0 C9 p q a →
              Section9.case_9_7_a_pairingVanishingData MF U H0 q := by
  classical
  intro h11 h92 hp96 hBarU hcaseA
  rcases h11 with
    ⟨_h10, hHMF, _htype11, _hHleD, _hUleD11, _hCeq, _hH0H,
      _hH0normM11, _hp11, _hquot11, _hchief11, hcomm11, _hpW2,
      _hqW1, _hPDef11, _hOddAnd92⟩
  rcases Section9.case_9_7_a_component_decomposition_sec9 hcaseA with
    ⟨hnormalH0, components, _hcard, _hnormalized, _hindep, hcomponents_top,
      hfactorAction, hconjugate⟩
  rcases hBarU with ⟨hC9leU, hnormalC9, _hbarUcard⟩
  let : (C9.subgroupOf U).Normal := hnormalC9
  have hUnormMF : U ≤ Subgroup.normalizer (MF : Set G) :=
    le_sup_left.trans
      (Section9.theorem_9_3_action_normalizes_and_solvable_sec9
        M MF U W1 W2 q h92).1
  let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
  rcases hp96 with ⟨hp', _hpval, h94, _h96⟩
  have h94Full := h94
  rcases h94 with
    ⟨_hH0MF, hMFleM, hH0normalM, _hH0normalMF, _hH0lt, _hbarElem,
      _htypeIIIIV⟩
  have hUleM : U ≤ M := by
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, hUleD,
        _hUnil, _hW1normU, _hcompDU, _hMFnotcyc, _hsecond, _hfitEq,
        _hfitLeD, _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hnormX⟩
    exact hUleD.trans section15_ambientDerived_le
  have hH0inv : IsInvariant U MF (H0.subgroupOf MF) :=
    Section9.subgroupOf_MF_isInvariant_of_subgroupOf_M_normal_sec9
      M MF U H0 hMFleM hUleM hH0normalM hUnormMF
  refine Exists.intro hnormalH0 ?_
  refine Exists.intro hUnormMF ?_
  refine Exists.intro hH0inv ?_
  refine Exists.intro components ⟨hcomponents_top, ?_⟩
  intro B _ pairing hmulLeft hmulRight hself hinvariant
  apply theorem_11_7_pairing_component_vanish_of_cross
    pairing hmulLeft hmulRight hself components hcomponents_top
  · intro i
    let : Fact (Nat.Prime p) := ⟨Section9.case_9_7_a_p_prime_sec9 hcaseA⟩
    exact isCyclic_of_prime_card (_hcard i)
  · intro i j hij x hx y hy
    by_contra hxy
    have hW1normU : W1 ≤ Subgroup.normalizer (U : Set G) := by
      rcases h92.typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
          _hUnil, hW1normUinM, _hcompDU, _hMFnotcyc, _hsecond, _hfitEq,
          _hfitLeD, _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hnormX⟩
      exact hW1normUinM.trans
        (subgroupNormalizerIn_le_normalizer M (U : Set G))
    let : Subgroup.Normalizes W1 U := ⟨hW1normU⟩
    have hW1normMF : W1 ≤ Subgroup.normalizer (MF : Set G) :=
      le_sup_right.trans
        (Section9.theorem_9_3_action_normalizes_and_solvable_sec9
          M MF U W1 W2 q h92).1
    have hC9inv : IsInvariant W1 U (C9.subgroupOf U) :=
      Section9.theorem_9_7_quotientCentralizerIn_isInvariant_W1_sec9
        h92 h94Full (Section9.case_9_7_a_quotientCentralizerIn_sec9 hcaseA)
        hW1normU hW1normMF
    let : MulDistribMulAction W1 (U ⧸ C9.subgroupOf U) :=
      quotientMulDistribMulAction (A := W1) (G := U)
        (C9.subgroupOf U) hC9inv
    rcases hconjugate with ⟨hqpos, hconjugate⟩
    let i0 : Fin q := ⟨0, hqpos⟩
    rcases hconjugate i with ⟨wi, hwi⟩
    rcases hconjugate j with ⟨wj, hwj⟩
    rcases hfactorAction i0 with
      ⟨_hnormalC0, ρ0, _hρ0cyclic, _hρ0card, hρ0action, hρ0ker⟩
    rcases hfactorAction i with
      ⟨_hnormalCi, ρi, _hρicyclic, _hρicard, hρiaction, hρiker⟩
    rcases hfactorAction j with
      ⟨_hnormalCj, ρj, _hρjcyclic, _hρjcard, hρjaction, _hρjker⟩
    rcases
        Section9.theorem_9_7_successorTransportFactorAction_eq_of_action_field_sec9
          hnormalC9 hC9inv wi hwi hρ0action hρiaction with
      ⟨ei, _hei, htransporti⟩
    rcases
        Section9.theorem_9_7_successorTransportFactorAction_eq_of_action_field_sec9
          hnormalC9 hC9inv wj hwj hρ0action hρjaction with
      ⟨ej, _hej, htransportj⟩
    let D : components i0 → components i0 → B :=
      fun a b => pairing (ei a : MF ⧸ H0.subgroupOf MF)
        (ej b : MF ⧸ H0.subgroupOf MF)
    have hDmulLeft : ∀ a b c, D (a * b) c = D a c * D b c := by
      intro a b c
      simpa [D] using hmulLeft
        (ei a : MF ⧸ H0.subgroupOf MF) (ei b) (ej c)
    have hDmulRight : ∀ a b c, D a (b * c) = D a b * D a c := by
      intro a b c
      simpa [D] using hmulRight
        (ei a : MF ⧸ H0.subgroupOf MF) (ej b) (ej c)
    have hDnontriv : ∃ a b, D a b ≠ 1 := by
      refine ⟨ei.symm ⟨x, hx⟩, ej.symm ⟨y, hy⟩, ?_⟩
      simpa [D] using hxy
    have hpairRelation :
        ∀ z : U ⧸ C9.subgroupOf U,
          ρ0 (wi • z) * ρ0 (wj • z) = 1 := by
      intro z
      obtain ⟨uz, huz⟩ :=
        QuotientGroup.mk'_surjective (C9.subgroupOf U) z
      subst z
      have hbasePrime : Nat.Prime (Nat.card (components i0)) := by
        rw [_hcard i0]
        exact Section9.case_9_7_a_p_prime_sec9 hcaseA
      let : Fact (Nat.Prime (Nat.card (components i0))) := ⟨hbasePrime⟩
      let : IsCyclic (components i0) :=
        isCyclic_of_prime_card (p := Nat.card (components i0)) rfl
      apply theorem_11_7_pairing_invariant_cyclic_aut_mul_eq_one
        hbasePrime
        D hDmulLeft hDmulRight hDnontriv
      intro aa bb
      have hti :=
        congrArg
          (fun ρ : (U ⧸ C9.subgroupOf U) →* MulAut (components i) =>
            ρ (QuotientGroup.mk' (C9.subgroupOf U) uz) (ei aa))
          htransporti
      have htj :=
        congrArg
          (fun ρ : (U ⧸ C9.subgroupOf U) →* MulAut (components j) =>
            ρ (QuotientGroup.mk' (C9.subgroupOf U) uz) (ej bb))
          htransportj
      change
        Section9.theorem_9_7_successorTransportFactorAction_sec9
            hnormalC9 hC9inv wi ei ρ0
              (QuotientGroup.mk' (C9.subgroupOf U) uz) (ei aa) =
          ρi (QuotientGroup.mk' (C9.subgroupOf U) uz) (ei aa) at hti
      change
        Section9.theorem_9_7_successorTransportFactorAction_sec9
            hnormalC9 hC9inv wj ej ρ0
              (QuotientGroup.mk' (C9.subgroupOf U) uz) (ej bb) =
          ρj (QuotientGroup.mk' (C9.subgroupOf U) uz) (ej bb) at htj
      rw [Section9.theorem_9_7_successorTransportFactorAction_apply_mk_sec9]
        at hti htj
      simp only [MulEquiv.symm_apply_apply] at hti htj
      have hρiCanonical :=
        theorem_11_7_factorAction_apply_eq_inv_smul
          MF H0 U C9 hUnormMF hH0inv hnormalC9
          (components i) ρi hρiaction
          (QuotientGroup.mk' (C9.subgroupOf U) uz) uz rfl (ei aa)
      have hρjCanonical :=
        theorem_11_7_factorAction_apply_eq_inv_smul
          MF H0 U C9 hUnormMF hH0inv hnormalC9
          (components j) ρj hρjaction
          (QuotientGroup.mk' (C9.subgroupOf U) uz) uz rfl (ej bb)
      change pairing
          (ei (ρ0 (QuotientGroup.mk' (C9.subgroupOf U) (wi • uz)) aa) :
            MF ⧸ H0.subgroupOf MF)
          (ej (ρ0 (QuotientGroup.mk' (C9.subgroupOf U) (wj • uz)) bb) :
            MF ⧸ H0.subgroupOf MF) =
        pairing (ei aa : MF ⧸ H0.subgroupOf MF) (ej bb)
      rw [hti, htj]
      rw [hρiCanonical, hρjCanonical]
      exact hinvariant uz⁻¹ (ei aa) (ej bb)
    have hinversion :
        ∀ z : U ⧸ C9.subgroupOf U,
          ρ0 ((wi * wj⁻¹) • z) = (ρ0 z)⁻¹ := by
      intro z
      have hz := hpairRelation (wj⁻¹ • z)
      have hz' :
          ρ0 ((wi * wj⁻¹) • z) * ρ0 z = 1 := by
        simpa [mul_smul] using hz
      exact (mul_eq_one_iff_eq_inv).mp hz'
    have hW1odd : Odd (Nat.card W1) :=
      Odd.of_dvd_nat IsMinCE.odd_order
        (Subgroup.card_subgroup_dvd_card W1)
    have hUodd : Odd (Nat.card U) :=
      Odd.of_dvd_nat IsMinCE.odd_order
        (Subgroup.card_subgroup_dvd_card U)
    have hbarUodd : Odd (Nat.card (U ⧸ C9.subgroupOf U)) :=
      Odd.of_dvd_nat hUodd
        (Subgroup.card_quotient_dvd_card (C9.subgroupOf U))
    have hρ0trivial : ∀ z : U ⧸ C9.subgroupOf U, ρ0 z = 1 :=
      theorem_11_7_hom_eq_one_of_odd_action_inversion
        hW1odd hbarUodd ρ0 (wi * wj⁻¹) hinversion
    have hallComponentsCentralized :
        ∀ uz : U, ∀ k : Fin q,
          Section9.quotientSubgroupCentralizedByElement
            MF H0 (components k) (uz : G) := by
      intro uz k
      rcases hconjugate k with ⟨wk, hwk⟩
      rcases hfactorAction k with
        ⟨_hnormalCk, ρk, _hρkcyclic, _hρkcard, hρkaction, hρkker⟩
      rcases
          Section9.theorem_9_7_successorTransportFactorAction_eq_of_action_field_sec9
            hnormalC9 hC9inv wk hwk hρ0action hρkaction with
        ⟨ek, _hek, htransportk⟩
      have hρkTrivial : ρk = 1 := by
        rw [← htransportk]
        ext z t
        change
          (Section9.theorem_9_7_successorTransportFactorAction_sec9
              hnormalC9 hC9inv wk ek ρ0
                (QuotientGroup.mk' (C9.subgroupOf U) z) t :
              MF ⧸ H0.subgroupOf MF) = (t : MF ⧸ H0.subgroupOf MF)
        rw [Section9.theorem_9_7_successorTransportFactorAction_apply_mk_sec9]
        rw [hρ0trivial]
        simp
      exact (hρkker (QuotientGroup.mk' (C9.subgroupOf U) uz)).mp
        (by rw [hρkTrivial]; rfl) uz rfl
    have hUleC9 : U ≤ C9 := by
      intro z hzU
      exact
        Section9.quotientCentralizerIn_mem_of_iSup_quotientSubgroupCentralizedByElement_sec9
          hnormalH0 hUnormMF hH0inv
          (Section9.case_9_7_a_quotientCentralizerIn_sec9 hcaseA)
          components hcomponents_top ⟨z, hzU⟩
          (hallComponentsCentralized ⟨z, hzU⟩)
    have hUC9 : U = C9 := le_antisymm hUleC9 hC9leU
    have hnotCentralized : ¬ Section9.quotientCentralizedBy MF H0 U := by
      rw [Section9.quotientCentralizedBy_iff_commutator_le_sec9]
      simpa [hHMF] using hcomm11
    exact hnotCentralized
      (Section9.quotientCentralizedBy_of_eq_quotientCentralizerIn_sec9
        (Section9.case_9_7_a_quotientCentralizerIn_sec9 hcaseA) hUC9)

/-- Apply PF `(9.7)` to its actual quotient-action kernel.  PF11's ordinary
centralizer `C_U(H)` is intentionally kept separate until `(11.7)` proves
`H0 = 1`. -/
private theorem theorem_11_case_9_7_split_of_exact_quotient_centralizer
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C C9 H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.hypothesis_9_2_statement M MF U W1 W2 q →
        (∃ hp : Nat.Primes,
          hp.val = p ∧
            Section9.hoReductionData M MF U W2 H0 hp ∧
            Section9.quotientChiefFactorData_9_6 M MF H0 W1 hp) →
          Section9.quotientCentralizerIn MF H0 U C9 →
          Section9.quotientBarUCardinality U C9 u →
            ((∃ a : ℕ,
              Section9.case_9_7_a_data M MF U W1 W2 H0 C9 p q a ∧
                Section9.case_9_7_a_pairingVanishingData MF U H0 q) ∨
              Section9.case_9_7_b_data M MF U W1 W2 H0 C9 p q u) := by
  intro h11 h92 hp96 hCent hBarU
  rcases Section9.theorem_9_7_source_core_sec9
      M MF U W1 W2 H0 C9 p q u h92 hp96 hCent hBarU with
    ⟨a, hcaseA⟩ | hcaseB
  · left
    refine ⟨a, hcaseA, ?_⟩
    exact theorem_11_case_9_7_a_pairingVanishing_source_bridge
      M MF H U C C9 H0 W1 W2 S τ p q u a h11 h92 hp96 hBarU hcaseA
  · exact Or.inr hcaseB

/-- Hypothesis `(11.2)` inherits the Section 5.2(b) isometry package from the
underlying PF `(10.1)` hypothesis. -/
private theorem theorem_11_hypothesis_5_2_b_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section5.hypothesis_5_2_b_statement S τ := by
  intro h11
  rcases h11 with ⟨h10, _hrest⟩
  rcases Section10.hypothesis_5_2_of_hypothesis_10_1_supported_data h10 with
    ⟨_hSetup, _R, _h52a, h52b, _h52c, _h52d, _h52e⟩
  exact h52b

/-- Hypothesis `(11.2)` supplies normality of the kernel of the canonical map
`W2 → H/H0`, namely `(H0 ∩ W2).subgroupOf W2`. -/
private theorem theorem_11_pf96_H0_inf_W2_normal_subgroupOf_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (((H0 ⊓ W2 : Subgroup G).subgroupOf W2)).Normal := by
  intro h11
  have hH0normM : section10NormalIn H0 M := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hH0normM
  have hW2M : W2 ≤ M := by
    rcases h11 with ⟨h10, _hrest⟩
    exact h10.2.2.2.2.1
  have hMnormH0 : M ≤ Subgroup.normalizer (H0 : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hH0normM.1).1 hH0normM.2
  have hW2normH0 : W2 ≤ Subgroup.normalizer (H0 : Set G) :=
    hW2M.trans hMnormH0
  have hW2normW2 : W2 ≤ Subgroup.normalizer (W2 : Set G) :=
    Subgroup.le_normalizer
  have hW2normInf : W2 ≤ Subgroup.normalizer ((H0 ⊓ W2 : Subgroup G) : Set G) := by
    intro x hx
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨hW2normH0 hx, hW2normW2 hx⟩
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_right).2 hW2normInf

/-- Hypothesis `(11.2)` also supplies normality of `H0` inside `MF`, after
rewriting the Section 11 notation `H = MF`. -/
private theorem theorem_11_pf96_H0_normal_subgroupOf_MF_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (H0.subgroupOf MF).Normal := by
  intro h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, hH0H, hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hOddAnd92⟩
  subst H
  have hH0MF : H0 ≤ MF := hH0H
  have hMFM : MF ≤ M := by
    rcases hPDef.1.1 with ⟨hMFM, _hMFnorm, _hMFnil, _hMFhall⟩
    exact hMFM
  have hMnormH0 : M ≤ Subgroup.normalizer (H0 : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hH0normM.1).1 hH0normM.2
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hH0MF).2
    (hMFM.trans hMnormH0)

/-- The kernel of the quotient map `W2 → MF/H0` is `H0 ∩ W2`, so the
quotient `W2/(H0 ∩ W2)` has the cardinality of the image of `W2` in `MF/H0`. -/
private theorem theorem_11_pf96_W2_quotient_card_eq_of_image_card
    {G : Type u}
    [Group G]
    [Finite G]
    (H0 W2 MF : Subgroup G)
    (p : ℕ)
    (hW2MF : W2 ≤ MF)
    [((H0 ⊓ W2 : Subgroup G).subgroupOf W2).Normal]
    [(H0.subgroupOf MF).Normal] :
    Nat.card ((W2.subgroupOf MF).map (QuotientGroup.mk' (H0.subgroupOf MF))) = p →
      Nat.card (W2 ⧸ (H0 ⊓ W2 : Subgroup G).subgroupOf W2) = p := by
  intro hmap
  let φ : W2 →* MF ⧸ H0.subgroupOf MF :=
    (QuotientGroup.mk' (H0.subgroupOf MF)).comp (Subgroup.inclusion hW2MF)
  have hker : φ.ker = (H0 ⊓ W2 : Subgroup G).subgroupOf W2 := by
    ext x
    simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hrange :
      φ.range = (W2.subgroupOf MF).map (QuotientGroup.mk' (H0.subgroupOf MF)) := by
    ext x
    constructor
    · rintro ⟨y, _hy, rfl⟩
      refine ⟨Subgroup.inclusion hW2MF y, ?_, rfl⟩
      change ((Subgroup.inclusion hW2MF y : MF) : G) ∈ W2
      exact y.property
    · rintro ⟨y, hyW2, rfl⟩
      exact ⟨⟨(y : G), hyW2⟩, by rfl⟩
  have hcard : Nat.card (W2 ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [hker, hrange, hmap] at hcard
  exact hcard


/-- If `W2/(H0 ∩ W2)` has the same order as `W2`, then the kernel
`H0 ∩ W2` is trivial. -/
private theorem theorem_11_pf96_H0_inf_W2_eq_bot_of_quotient_card_eq
    {G : Type u}
    [Group G]
    [Finite G]
    (H0 W2 : Subgroup G)
    [(((H0 ⊓ W2 : Subgroup G).subgroupOf W2)).Normal] :
    Nat.card (W2 ⧸ (H0 ⊓ W2 : Subgroup G).subgroupOf W2) = Nat.card W2 →
      H0 ⊓ W2 = ⊥ := by
  intro hcard
  let N : Subgroup W2 := (H0 ⊓ W2 : Subgroup G).subgroupOf W2
  have hNbot : N = ⊥ := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (s := N)
    have hNcard : Nat.card N = 1 := by
      have hpos : 0 < Nat.card W2 := Nat.card_pos
      change Nat.card (W2 ⧸ (H0 ⊓ W2 : Subgroup G).subgroupOf W2) =
        Nat.card W2 at hcard
      rw [hcard] at hmul
      symm
      exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
    exact (Subgroup.eq_bot_iff_card (H := N)).2 hNcard
  have hdisj : Disjoint (H0 ⊓ W2 : Subgroup G) W2 :=
    Subgroup.subgroupOf_eq_bot.mp hNbot
  exact hdisj.eq_bot_of_le inf_le_right

/-- Source-facing PF `(9.6)` image output: the image of `W2` in `MF/H0` has
cardinality `p`. This is the Lean form of the source assertion that
`\overline W₂` is the image of `W2` in `\overline H`. -/
private theorem theorem_11_pf96_W2_image_card_eq_source_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    [(H0.subgroupOf MF).Normal] :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Nat.card ((W2.subgroupOf MF).map (QuotientGroup.mk' (H0.subgroupOf MF))) = p := by
  intro h11
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  subst H
  let hp' : Nat.Primes := ⟨p, hp⟩
  have h11' :
      hypothesis_11_2_data M MF MF U C H0 W1 W2 S τ p q := by
    exact ⟨h10, rfl, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  have h94 : Section9.hoReductionData M MF U W2 H0 hp' :=
    theorem_11_hoReductionData_of_hypothesis
      M MF MF U C H0 W1 W2 S τ p q hp h11'
  have h92Nat :
      Section9.hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := by
    exact Section9.hypothesis_9_2_with_card_W1_sec9 hOddAnd92.2
  rcases Section9.theorem_9_6_typeIIIIV_cardinality_source_core_sec9
      M MF U W1 W2 H0 hp' h92Nat h94 htype with
    ⟨hWbar2, _hcard⟩
  rcases hWbar2 with ⟨hH0normMF, hWbar2card⟩
  let : (H0.subgroupOf MF).Normal := hH0normMF
  have h92 : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
    theorem_11_hypothesis_9_2_of_hypothesis
      M MF MF U C H0 W1 W2 S τ p q h11'
  rcases Section9.theorem_9_3_action_normalizes_and_solvable_sec9
      M MF U W1 W2 q h92 with
    ⟨hUW1normMF, hsolvMF⟩
  have hW1normMF : W1 ≤ Subgroup.normalizer (MF : Set G) :=
    le_sup_right.trans hUW1normMF
  let : Subgroup.Normalizes W1 MF := ⟨hW1normMF⟩
  have hMnormH0 : M ≤ Subgroup.normalizer (H0 : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hH0normM.1).1 hH0normM.2
  have hW1M : W1 ≤ M := by
    rcases h10 with
      ⟨_hMmax, _htypeData, _hS, hW1M, _hW2M, _hW12M, _hDadeA0, _h46,
        _hNotation10, _h52⟩
    exact hW1M
  have hW1normH0 : W1 ≤ Subgroup.normalizer (H0 : Set G) :=
    hW1M.trans hMnormH0
  have hH0MF : H0 ≤ MF := hH0H
  have hH0inv : IsInvariant W1 MF (H0.subgroupOf MF) :=
    isInvariant_subgroupOf_of_le_normalizer
      (A := W1) (H := MF) (K := H0) hW1normMF hW1normH0 hH0MF
  let : MulDistribMulAction W1 (MF ⧸ H0.subgroupOf MF) :=
    quotientMulDistribMulAction (A := W1) (G := MF) (H0.subgroupOf MF) hH0inv
  let : MulAction.QuotientAction W1 (H0.subgroupOf MF) :=
    quotientAction_of_isInvariant (A := W1) (G := MF) (H0.subgroupOf MF) hH0inv
  have hfixedPred :
      ∀ x : MF ⧸ H0.subgroupOf MF,
        x ∈ fixedPointSubgroup W1 (MF ⧸ H0.subgroupOf MF) ↔
          ∀ h : MF, QuotientGroup.mk' (H0.subgroupOf MF) h = x →
            ∀ w : G, w ∈ W1 → ⁅w, (h : G)⁆ ∈ H0 := by
    intro x
    constructor
    · intro hx h hmk w hw
      let a : W1 := ⟨w, hw⟩
      have hfix : a • x = x := by
        simpa [fixedPointSubgroup] using hx a
      have hqeq :
          QuotientGroup.mk' (H0.subgroupOf MF) (a • h) =
            QuotientGroup.mk' (H0.subgroupOf MF) h := by
        calc
          QuotientGroup.mk' (H0.subgroupOf MF) (a • h) =
              a • QuotientGroup.mk' (H0.subgroupOf MF) h := by
                simp
          _ = a • x := by rw [hmk]
          _ = x := hfix
          _ = QuotientGroup.mk' (H0.subgroupOf MF) h := hmk.symm
      have hmem : ((a • h) / h) ∈ H0.subgroupOf MF :=
        (QuotientGroup.eq_iff_div_mem).1 hqeq
      have hmemG : (((a • h : MF) : G) * (h : G)⁻¹) ∈ H0 := by
        simpa [Subgroup.mem_subgroupOf, div_eq_mul_inv] using hmem
      have hsmulG : ((a • h : MF) : G) = (a : G) * (h : G) * (a : G)⁻¹ := by
        simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]
      rw [hsmulG] at hmemG
      simpa [a, commutatorElement_def, mul_assoc] using hmemG
    · intro hx
      rw [FixedPoints.mem_subgroup]
      intro a
      revert hx
      refine QuotientGroup.induction_on x ?_
      intro h hx
      have hcomm : ⁅(a : G), (h : G)⁆ ∈ H0 :=
        hx h rfl (a : G) a.property
      have hmem : ((a • h) / h) ∈ H0.subgroupOf MF := by
        have hcommG : ((a : G) * (h : G) * (a : G)⁻¹ * (h : G)⁻¹) ∈ H0 := by
          simpa [commutatorElement_def, mul_assoc] using hcomm
        have hsmulG : ((a • h : MF) : G) = (a : G) * (h : G) * (a : G)⁻¹ := by
          simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]
        have hmemG : (((a • h : MF) : G) * (h : G)⁻¹) ∈ H0 := by
          rw [hsmulG]
          exact hcommG
        simpa [Subgroup.mem_subgroupOf, div_eq_mul_inv] using hmemG
      have hqeq :
          QuotientGroup.mk' (H0.subgroupOf MF) (a • h) =
            QuotientGroup.mk' (H0.subgroupOf MF) h :=
        (QuotientGroup.eq_iff_div_mem).2 hmem
      calc
        a • QuotientGroup.mk' (H0.subgroupOf MF) h =
            QuotientGroup.mk' (H0.subgroupOf MF) (a • h) := by
              simp
        _ = QuotientGroup.mk' (H0.subgroupOf MF) h := hqeq
  have hfixedCard :
      Nat.card (fixedPointSubgroup W1 (MF ⧸ H0.subgroupOf MF)) = p := by
    have hcardSubtype :
        Nat.card (fixedPointSubgroup W1 (MF ⧸ H0.subgroupOf MF)) =
          Nat.card {x : MF ⧸ H0.subgroupOf MF //
            ∀ h : MF, QuotientGroup.mk' (H0.subgroupOf MF) h = x →
              ∀ w : G, w ∈ W1 → ⁅w, (h : G)⁆ ∈ H0} :=
      Nat.card_congr ((Equiv.refl (MF ⧸ H0.subgroupOf MF)).subtypeEquiv hfixedPred)
    simpa [hp'] using hcardSubtype.trans hWbar2card
  have hcopMFUW1 : Nat.Coprime (Nat.card MF) (Nat.card (U ⊔ W1 : Subgroup G)) :=
    Section9.nat_card_MF_coprime_U_sup_W1_of_hypothesis_9_2_sec9
      M MF U W1 W2 q h92
  have hcopW1MF : Nat.Coprime (Nat.card W1) (Nat.card MF) := by
    have hcopMF_W1 : Nat.Coprime (Nat.card MF) (Nat.card W1) :=
      hcopMFUW1.coprime_dvd_right (Subgroup.card_dvd_of_le le_sup_right)
    exact hcopMF_W1.symm
  have hfixedQuot :
      fixedPointSubgroup W1 (MF ⧸ H0.subgroupOf MF) =
        (fixedPointSubgroup W1 MF).map (QuotientGroup.mk' (H0.subgroupOf MF)) :=
    fixedPointSubgroup_quotient_eq_map_of_solvable_coprime_action
      (G := MF) (A := W1) hsolvMF hcopW1MF (π := (∅ : Set Nat.Primes))
      (H0.subgroupOf MF) hH0inv
  have hfixedMF :
      fixedPointSubgroup W1 MF = (subgroupCentralizerIn MF W1).subgroupOf MF :=
    fixedPointSubgroup_subgroup_conj_eq_subgroupCentralizerIn MF W1 hW1normMF
  have hcent : subgroupCentralizerIn MF W1 = W2 :=
    Section9.subgroupCentralizerIn_W1_eq_W2_of_hypothesis_9_2_sec9
      M MF U W1 W2 q h92
  have himage :
      fixedPointSubgroup W1 (MF ⧸ H0.subgroupOf MF) =
        (W2.subgroupOf MF).map (QuotientGroup.mk' (H0.subgroupOf MF)) := by
    rw [hfixedQuot, hfixedMF, hcent]
  rw [← himage]
  exact hfixedCard

/-- The PF `(9.6)` source output `|\overline W₂| = p`, written as the
quotient cardinality of the image of `W2` in `H/H0`. -/
private theorem theorem_11_pf96_W2_quotient_card_eq_source_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q) →
      letI : (((H0 ⊓ W2 : Subgroup G).subgroupOf W2)).Normal :=
        theorem_11_pf96_H0_inf_W2_normal_subgroupOf_of_hypothesis
          M MF H U C H0 W1 W2 S τ p q h11
      Nat.card (W2 ⧸ (H0 ⊓ W2 : Subgroup G).subgroupOf W2) = p := by
  intro h11
  let : (((H0 ⊓ W2 : Subgroup G).subgroupOf W2)).Normal :=
    theorem_11_pf96_H0_inf_W2_normal_subgroupOf_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  let : (H0.subgroupOf MF).Normal :=
    theorem_11_pf96_H0_normal_subgroupOf_MF_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hW2MF : W2 ≤ MF := by
    have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
      theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
    rcases hPDef with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMD, _hUleD, _hUnil,
        _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
        hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
    exact (le_inf_iff.mp hW2le).1
  have hmap :
      Nat.card ((W2.subgroupOf MF).map (QuotientGroup.mk' (H0.subgroupOf MF))) = p :=
    theorem_11_pf96_W2_image_card_eq_source_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  exact theorem_11_pf96_W2_quotient_card_eq_of_image_card H0 W2 MF p hW2MF hmap

/-- The PF `(9.6)` fixed quotient subgroup output as it is used in Section 11:
`H0 ∩ W2 = 1`. This is a formal consequence of `|\overline W₂| = p` together
with the Type `P` III/IV field `p = |W2|`. -/
public theorem theorem_11_pf96_H0_inf_W2_eq_bot_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ⊓ W2 = ⊥ := by
  intro h11
  let : (((H0 ⊓ W2 : Subgroup G).subgroupOf W2)).Normal :=
    theorem_11_pf96_H0_inf_W2_normal_subgroupOf_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hquot :
      Nat.card (W2 ⧸ (H0 ⊓ W2 : Subgroup G).subgroupOf W2) = p :=
    theorem_11_pf96_W2_quotient_card_eq_source_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hpW2 : p = Nat.card W2 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hpW2
  exact theorem_11_pf96_H0_inf_W2_eq_bot_of_quotient_card_eq H0 W2
    (hquot.trans hpW2)


/-- The `|H/H0| = p^q` cardinal output of PF `(9.6)`, separated from the
Section 11-specific quotient-image bridge for `W2`. -/
public theorem theorem_11_pf96_H_quotient_card_eq_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hH0normH : (H0.subgroupOf H).Normal) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      letI : (H0.subgroupOf H).Normal := hH0normH
      Nat.card (H ⧸ H0.subgroupOf H) = p ^ q := by
  intro h11
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  subst H
  let hp' : Nat.Primes := ⟨p, hp⟩
  have h11' :
      hypothesis_11_2_data M MF MF U C H0 W1 W2 S τ p q := by
    exact ⟨h10, rfl, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  have h94 : Section9.hoReductionData M MF U W2 H0 hp' :=
    theorem_11_hoReductionData_of_hypothesis
      M MF MF U C H0 W1 W2 S τ p q hp h11'
  have h92Nat :
      Section9.hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := by
    exact Section9.hypothesis_9_2_with_card_W1_sec9 hOddAnd92.2
  rcases Section9.theorem_9_6_typeIIIIV_cardinality_source_core_sec9
      M MF U W1 W2 H0 hp' h92Nat h94 htype with
    ⟨_hWbar2, hcard⟩
  simpa [hp', hqW1] using hcard


/-- The Section 11 subfamily definition agrees with the Section 6 induced
kernel family once the subgroup is known to lie normally in `M'`. -/
private theorem theorem_11_inducedKernelFamily_of_subfamily
    {G : Type u}
    [Group G]
    [Finite G]
    (M A : Subgroup G)
    (S SA : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ →
      A.subgroupOf M ≤ derivedSubgroup M →
      (A.subgroupOf M).Normal →
      section11Subfamily A S SA →
        Section6.inducedKernelFamily (derivedSubgroup M) (A.subgroupOf M) SA := by
  intro h61 hA_le_K hA_norm hSA
  rcases h61 with ⟨_h52, hKnorm, _hsolv, hS⟩
  rcases hS with ⟨_hbot_le, hSiff⟩
  refine ⟨hA_le_K, ?_⟩
  intro χ
  constructor
  · intro hχ
    rcases (hSA.2 χ).mp hχ with ⟨hχS, hχkerA⟩
    rcases (hSiff χ).mp hχS with ⟨θ, hθirr, _hθkerBot, hθne, hχeq⟩
    refine ⟨θ, hθirr, ?_, hθne, hχeq⟩
    rcases hθirr with ⟨n, ρ, _hρirr, hθchar⟩
    subst hθchar
    have hindKer :
        Section1.subgroupInKernel' (Section1.inducedCF (derivedSubgroup M) ρ.character)
          (A.subgroupOf M) := by
      exact Section1.subgroupInKernel'_of_eq hχeq hχkerA
    exact (Section1.proposition_1_6_a (derivedSubgroup M) (A.subgroupOf M)
      hA_le_K ρ).mpr hindKer
  · rintro ⟨θ, hθirr, hθkerA, hθne, rfl⟩
    refine (hSA.2 _).mpr ⟨?_, ?_⟩
    · refine (hSiff _).mpr ⟨θ, hθirr, ?_, hθne, rfl⟩
      intro a
      have haMmem : ((a : derivedSubgroup M) : M) ∈ (⊥ : Subgroup M) := by
        exact Subgroup.mem_subgroupOf.mp a.property
      have haM : ((a : derivedSubgroup M) : M) = 1 := Subgroup.mem_bot.mp haMmem
      have haK : (a : derivedSubgroup M) = 1 := Subtype.ext haM
      rw [haK]
      rfl
    · rcases hθirr with ⟨n, ρ, _hρirr, hθchar⟩
      subst hθchar
      exact (Section1.proposition_1_6_a (derivedSubgroup M) (A.subgroupOf M)
        hA_le_K ρ).mp hθkerA

/-- The Section 11 subfamily definition agrees with the PF `(6.3)` induced
kernel family once `H₀C` is known to lie normally in `M'`. -/
private theorem theorem_11_3_inducedKernelFamily_of_subfamily
    {G : Type u}
    [Group G]
    [Finite G]
    (M C H0 : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ →
      (H0 ⊔ C).subgroupOf M ≤ derivedSubgroup M →
      ((H0 ⊔ C).subgroupOf M).Normal →
      section11Subfamily (H0 ⊔ C) S SH0C →
        Section6.inducedKernelFamily (derivedSubgroup M) ((H0 ⊔ C).subgroupOf M) SH0C := by
  exact theorem_11_inducedKernelFamily_of_subfamily M (H0 ⊔ C) S SH0C τ

/-- Add the formal easy components of the concrete `(6.3)` package:
`1` is normal, `1 ≤ H₀C`, and `H₀C ≤ HC`. -/
private theorem theorem_11_3_sixThreeComponents_of_core
    {G : Type u}
    [Group G]
    [Finite G]
    (M H C H0 : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ →
      H0 ≤ H →
      (H ⊔ C).subgroupOf M ≤ derivedSubgroup M →
      Group.IsNilpotent ((H ⊔ C).subgroupOf M) →
      section11Subfamily (H0 ⊔ C) S SH0C →
      theorem_11_3_sixThreeCoreData M H C H0 →
        theorem_11_3_sixThreeComponents M H C H0 S SH0C τ := by
  intro h61 hH0H hHCK hHCnil hsub hcore
  dsimp [theorem_11_3_sixThreeCoreData, theorem_11_3_sixThreeComponents] at hcore ⊢
  rcases hcore with ⟨hH0CN, hHCN, hindex⟩
  have hSK : Section6.inducedKernelFamily (derivedSubgroup M) (⊥ : Subgroup M) S :=
    h61.2.2.2
  have hnil : Section6.nilpotentQuotient (⊥ : Subgroup M) ((H ⊔ C).subgroupOf M) :=
    Section6.theorem_6_8_nilpotentQuotient_bot
      ((H ⊔ C).subgroupOf M) hHCN hHCnil
  have hH0CHC : (H0 ⊔ C).subgroupOf M ≤ (H ⊔ C).subgroupOf M :=
    theorem_11_3_H0C_subgroupOf_le_HC_subgroupOf M H C H0 hH0H
  have hH0CK : (H0 ⊔ C).subgroupOf M ≤ derivedSubgroup M :=
    hH0CHC.trans hHCK
  have hSH0C : Section6.inducedKernelFamily (derivedSubgroup M) ((H0 ⊔ C).subgroupOf M) SH0C :=
    theorem_11_3_inducedKernelFamily_of_subfamily M C H0 S SH0C τ h61 hH0CK hH0CN hsub
  exact ⟨h61, inferInstance, hH0CN, hHCN, hSK, bot_le,
    hH0CHC, hHCK, hnil,
    hSH0C, hindex⟩

/-- Convert the concrete source-substituted `(6.3)` hypotheses into the
existential package consumed by the `(11.3)` coherence bridge. -/
private theorem theorem_11_3_sixThreeData_of_components
    {G : Type u}
    [Group G]
    [Finite G]
    (M H C H0 : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    theorem_11_3_sixThreeComponents M H C H0 S SH0C τ →
      theorem_11_3_sixThreeData M S SH0C τ := by
  intro h
  exact ⟨derivedSubgroup M, ⊥, (H0 ⊔ C).subgroupOf M, (H ⊔ C).subgroupOf M, h⟩

/-- The PF `(6.3)` part of `(11.3)`, isolated from the data-construction step. -/
private theorem theorem_11_3_coherent_S_of_sixThreeData
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    theorem_11_3_sixThreeData M S SH0C τ →
      Section6.coherentFamily SH0C τ →
        Section6.coherentFamily S τ := by
  rintro ⟨K, M0, H0C, HC, h61, hM0N, hH0CN, hHCN, hSM, hM0H0C,
    hH0CHC, hHCK, hnil, hSH0C, hindex⟩ hcohSH0C
  exact (Section6.theorem_6_3 K M0 H0C HC S S SH0C τ) h61 hM0N hH0CN hHCN
    hSM hM0H0C hH0CHC hHCK hnil hSH0C hcohSH0C hindex

/-- Proof placeholder for `theorem_11_3_statement`. -/
public theorem theorem_11_3
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SH0C : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H0 ⊔ C) S SH0C →
        ¬ Section6.coherentFamily SH0C τ := by
  intro h11 hSH0C hcohSH0C
  have hcohS : Section6.coherentFamily S τ := by
    have h63 : theorem_11_3_sixThreeData M S SH0C τ := by
      have hcomponents : theorem_11_3_sixThreeComponents M H C H0 S SH0C τ := by
        have h61 : Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ :=
          theorem_11_3_sixOneData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
        have hcore : theorem_11_3_sixThreeCoreData M H C H0 := by
          -- Source step: prove the nontrivial PF `(6.3)` hypotheses from `(11.2)`,
          -- `(9.6)`, and `(11.1)`.
          dsimp [theorem_11_3_sixThreeCoreData]
          refine ⟨?_, ?_, ?_⟩
          · exact (theorem_11_3_core_normalities_of_hypothesis
              M MF H U C H0 W1 W2 S τ p q h11).1
          · exact (theorem_11_3_core_normalities_of_hypothesis
              M MF H U C H0 W1 W2 S τ p q h11).2
          · have h11' := h11
            rcases h11' with
              ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
                _hp, hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
            rcases hquot with ⟨hH0normH, _hquotNontrivial, _hquotElementary⟩
            let : (H0.subgroupOf H).Normal := hH0normH
            have hquotCard : Nat.card (H ⧸ H0.subgroupOf H) = p ^ q :=
              theorem_11_pf96_H_quotient_card_eq_of_hypothesis
                M MF H U C H0 W1 W2 S τ p q hH0normH h11
            have hleft :
                ((H0 ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M) =
                  Nat.card (H ⧸ H0.subgroupOf H) :=
              theorem_11_3_relIndex_subgroupOf_eq_quotient_card_of_hypothesis
                M MF H U C H0 W1 W2 S τ p q h11
            have hright : (derivedSubgroup M).relIndex (⊤ : Subgroup M) = q :=
              theorem_11_3_derived_relIndex_top_eq_q_of_hypothesis
                M MF H U C H0 W1 W2 S τ p q h11
            rw [hleft]
            change Nat.card (H ⧸ H0.subgroupOf H) >
              4 * ((derivedSubgroup M).relIndex (⊤ : Subgroup M)) ^ 2 + 1
            rw [hright]
            rcases theorem_11_3_arithmetic_data_of_hypothesis
                M MF H U C H0 W1 W2 S τ p q h11 with
              ⟨hp', hq', hpodd, hqodd, hpne⟩
            rw [hquotCard]
            exact (theorem_11_1 p q) hp' hq' hpodd hqodd hpne
        exact theorem_11_3_sixThreeComponents_of_core M H C H0 S SH0C τ
          h61
          (theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11)
          (theorem_11_3_HC_subgroupOf_le_derivedSubgroup_of_hypothesis
            M MF H U C H0 W1 W2 S τ p q h11)
          (theorem_11_3_HC_nilpotent_subgroupOf_M_of_hypothesis
            M MF H U C H0 W1 W2 S τ p q h11)
          hSH0C
          hcore
      exact theorem_11_3_sixThreeData_of_components M H C H0 S SH0C τ hcomponents
    exact theorem_11_3_coherent_S_of_sixThreeData M S SH0C τ h63 hcohSH0C
  exact (theorem_11_3_not_coherent_S_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11) hcohS

/-- A subgroup strictly below the ambient derived subgroup remains strictly
below the internal derived subgroup after transporting to `M`. -/
private theorem theorem_11_4_subgroupOf_lt_derivedSubgroup_of_lt_ambientDerived
    {G : Type u}
    [Group G]
    (M A : Subgroup G) :
    A < ambientDerivedSubgroup M →
      A.subgroupOf M < derivedSubgroup M := by
  intro hA_lt_D
  have hA_le_D : A ≤ ambientDerivedSubgroup M := hA_lt_D.le
  have hA_le_K : A.subgroupOf M ≤ derivedSubgroup M :=
    theorem_11_3_subgroupOf_le_derivedSubgroup_of_le_ambientDerived M A hA_le_D
  refine lt_of_le_of_ne hA_le_K ?_
  intro hEq
  have hD_le_A : ambientDerivedSubgroup M ≤ A := by
    intro x hxD
    have hxM : x ∈ M := section15_ambientDerived_le (M := M) hxD
    have hxK : (⟨x, hxM⟩ : M) ∈ derivedSubgroup M := by
      rw [← section15_ambientDerived_subgroupOf_eq]
      exact hxD
    have hxA_sub : (⟨x, hxM⟩ : M) ∈ A.subgroupOf M := by
      simpa [hEq] using hxK
    exact Subgroup.mem_subgroupOf.mp hxA_sub
  exact hA_lt_D.not_ge hD_le_A

/-- In the `(11.4)` substitution, `H₀C` is strictly contained in `HC`.

The strictness is the nontriviality of the chief quotient `H/H₀`, transported
through the disjoint product with `C`. -/
private theorem theorem_11_4_H0C_subgroupOf_lt_HC_subgroupOf_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (H0 ⊔ C).subgroupOf M < (H ⊔ C).subgroupOf M := by
  intro h11
  have hH0H : H0 ≤ H :=
    theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hBD : (H0 ⊔ C).subgroupOf M ≤ (H ⊔ C).subgroupOf M :=
    theorem_11_3_H0C_subgroupOf_le_HC_subgroupOf M H C H0 hH0H
  refine lt_of_le_of_ne hBD ?_
  intro hEq
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, hquot, _hchief, _hcomm, _hpW2, _hqW1⟩
  rcases hquot with ⟨hH0normH, hquotNontrivial, _hquotElementary⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  have hleft :
      ((H0 ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M) =
        Nat.card (H ⧸ H0.subgroupOf H) :=
    theorem_11_3_relIndex_subgroupOf_eq_quotient_card_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q
      (by
        exact ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
          _hp, ⟨hH0normH, hquotNontrivial, _hquotElementary⟩,
          _hchief, _hcomm, _hpW2, _hqW1⟩)
  have hDleB : (H ⊔ C).subgroupOf M ≤ (H0 ⊔ C).subgroupOf M := by
    simp [hEq]
  have hrel_one :
      ((H0 ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M) = 1 :=
    (Subgroup.relIndex_eq_one).2 hDleB
  have hcard_one : Nat.card (H ⧸ H0.subgroupOf H) = 1 := by
    simpa [hleft] using hrel_one
  have hsubsingleton : Subsingleton (H ⧸ H0.subgroupOf H) :=
    (Nat.card_eq_one_iff_unique.mp hcard_one).1
  exact (not_subsingleton_iff_nontrivial.mpr hquotNontrivial) hsubsingleton

/-- In the `(11.4)` substitution, the quotient `HC/H₀C` is central in
itself, expressed as the commutator containment used by PF `(6.2)`. -/
private theorem theorem_11_4_commutator_HC_subgroupOf_le_H0C_subgroupOf_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ⁅(H ⊔ C).subgroupOf M, (H ⊔ C).subgroupOf M⁆ ≤
        (H0 ⊔ C).subgroupOf M := by
  intro h11
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1⟩
  have h11' :
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q := by
    exact ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1⟩
  rcases hquot with ⟨hH0normH, _hquotNontrivial, hquotElementary⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  have : IsElementaryAbelian p (H ⧸ H0.subgroupOf H) := hquotElementary
  have hHquotComm : Std.Commutative (· * · : H ⧸ H0.subgroupOf H → _ → _) := by
    infer_instance
  have hHquotComm' : IsMulCommutative (H ⧸ H0.subgroupOf H) := ⟨hHquotComm⟩
  have hHcomm_le_H0 : _root_.commutator H ≤ H0.subgroupOf H :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le
      (G := H) (N := H0.subgroupOf H)).1 hHquotComm'
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hH0M : H0 ≤ M := hH0H.trans hHM
  have hHnormM : (H.subgroupOf M).Normal :=
    theorem_11_3_H_normal_subgroupOf_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hNnorm : ((H0 ⊔ C).subgroupOf M).Normal :=
    (theorem_11_3_core_normalities_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11').1
  let N : Subgroup M := (H0 ⊔ C).subgroupOf M
  have hNnorm' : N.Normal := by
    simpa [N] using hNnorm
  let qN : M →* M ⧸ N := QuotientGroup.mk' N
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [← QuotientGroup.eq_one_iff (N := N) (x := ⁅x, y⁆)]
  have hHC_eq :
      (H ⊔ C).subgroupOf M = H.subgroupOf M ⊔ C.subgroupOf M := by
    exact Subgroup.subgroupOf_sup hHM hCM
  have hx_sup : x ∈ H.subgroupOf M ⊔ C.subgroupOf M := by
    simpa [hHC_eq] using hx
  have hy_sup : y ∈ H.subgroupOf M ⊔ C.subgroupOf M := by
    simpa [hHC_eq] using hy
  rcases (Subgroup.mem_sup_of_normal_left
      (s := H.subgroupOf M) (t := C.subgroupOf M) (x := x)).1 hx_sup with
    ⟨xh, hxhH, xc, hxcC, hx_eq⟩
  rcases (Subgroup.mem_sup_of_normal_left
      (s := H.subgroupOf M) (t := C.subgroupOf M) (x := y)).1 hy_sup with
    ⟨yh, hyhH, yc, hycC, hy_eq⟩
  have hxcN : xc ∈ N := by
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_sup_right (show (xc : G) ∈ C from
      Subgroup.mem_subgroupOf.mp hxcC))
  have hycN : yc ∈ N := by
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_sup_right (show (yc : G) ∈ C from
      Subgroup.mem_subgroupOf.mp hycC))
  have hx_q : qN x = qN xh := by
    rw [← hx_eq]
    apply QuotientGroup.eq_iff_div_mem.mpr
    change (xh * xc) / xh ∈ N
    have hconj : xh * xc * xh⁻¹ ∈ N := hNnorm'.conj_mem _ hxcN xh
    simpa [div_eq_mul_inv, mul_assoc] using hconj
  have hy_q : qN y = qN yh := by
    rw [← hy_eq]
    apply QuotientGroup.eq_iff_div_mem.mpr
    change (yh * yc) / yh ∈ N
    have hconj : yh * yc * yh⁻¹ ∈ N := hNnorm'.conj_mem _ hycN yh
    simpa [div_eq_mul_inv, mul_assoc] using hconj
  have hxh_comm_yh_mem : ⁅xh, yh⁆ ∈ N := by
    have hxhH_G : (xh : G) ∈ H := Subgroup.mem_subgroupOf.mp hxhH
    have hyhH_G : (yh : G) ∈ H := Subgroup.mem_subgroupOf.mp hyhH
    let xH : H := ⟨(xh : G), hxhH_G⟩
    let yH : H := ⟨(yh : G), hyhH_G⟩
    have hcommH : ⁅xH, yH⁆ ∈ H0.subgroupOf H := by
      exact hHcomm_le_H0 (Subgroup.commutator_mem_commutator
        (H₁ := (⊤ : Subgroup H)) (H₂ := (⊤ : Subgroup H)) trivial trivial)
    have hcommH0G : (⁅(xh : G), (yh : G)⁆ : G) ∈ H0 :=
      Subgroup.mem_subgroupOf.mp hcommH
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_sup_left hcommH0G)
  have hcomm_xh_yh_q_one : qN ⁅xh, yh⁆ = 1 :=
    (QuotientGroup.eq_one_iff (N := N) (x := ⁅xh, yh⁆)).2 hxh_comm_yh_mem
  have hcommute_xh_yh : qN xh * qN yh = qN yh * qN xh := by
    have hcomm_q : ⁅qN xh, qN yh⁆ = 1 := by
      simpa [qN, map_commutatorElement] using hcomm_xh_yh_q_one
    exact commutatorElement_eq_one_iff_mul_comm.mp hcomm_q
  have hcommute_xy : qN x * qN y = qN y * qN x := by
    simpa [hx_q, hy_q] using hcommute_xh_yh
  have hcomm_q : ⁅qN x, qN y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr hcommute_xy
  change qN ⁅x, y⁆ = 1
  simpa [map_commutatorElement] using hcomm_q

/-- The concrete central quotient package used by PF `(6.2)` in the proof of
`(11.4)`, with `B = H₀C` and `C = D = HC`. -/
private theorem theorem_11_4_centralQuotientHypothesis_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section6.centralQuotientHypothesis (derivedSubgroup M)
        ((H0 ⊔ C).subgroupOf M)
        ((H ⊔ C).subgroupOf M)
        ((H ⊔ C).subgroupOf M) := by
  intro h11
  have hlt :
      (H0 ⊔ C).subgroupOf M < (H ⊔ C).subgroupOf M :=
    theorem_11_4_H0C_subgroupOf_lt_HC_subgroupOf_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hleK :
      (H ⊔ C).subgroupOf M ≤ derivedSubgroup M :=
    theorem_11_3_HC_subgroupOf_le_derivedSubgroup_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hnorms :
      ((H0 ⊔ C).subgroupOf M).Normal ∧
        ((H ⊔ C).subgroupOf M).Normal :=
    theorem_11_3_core_normalities_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  exact
    ⟨hlt.le, le_rfl, hleK, hnorms.1, hnorms.2, hnorms.2,
      theorem_11_4_commutator_HC_subgroupOf_le_H0C_subgroupOf_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11⟩

/-- Inside the derived subgroup `M' = H U`, the index of `HC` is the index of
`C` in `U`, hence `|U| / |C|`. -/
private theorem theorem_11_4_relIndex_HC_derived_eq_card_U_div_card_C
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ((H ⊔ C).subgroupOf M).relIndex (derivedSubgroup M) =
        Nat.card U / Nat.card C := by
  intro h11
  let D : Subgroup G := ambientDerivedSubgroup M
  have h11' :
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q := h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, hHleD, hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hModd⟩
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, _hW1normU,
      hcomp, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
      _hW2ne, _hcentW1, _hW0norm⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  have hHC_le_D : H ⊔ C ≤ D := by
    dsimp [D]
    exact sup_le hHleD (hC_le_U.trans hUleD)
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le (M := M)
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hHnormM : (H.subgroupOf M).Normal :=
    theorem_11_3_H_normal_subgroupOf_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hMnormH : M ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHM
  have hDnormH : D ≤ Subgroup.normalizer (H : Set G) := hDleM.trans hMnormH
  have hHnormD : (H.subgroupOf D).Normal := by
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hHleD).2 hDnormH
  have hHnormalInD : section10NormalIn H D := ⟨hHleD, hHnormD⟩
  have hcompH : section12ComplementIn D H U := by
    dsimp [D]
    simpa [hHMF] using hcomp
  have hcomp_symm : section12ComplementIn D U H := by
    refine ⟨hcompH.2.1, hcompH.1, ?_, hcompH.2.2.2.symm⟩
    rw [hcompH.2.2.1, sup_comm]
  have hcompUH : (U.subgroupOf D).IsComplement' (H.subgroupOf D) :=
    section15_normal_complementIn_isComplement' hcomp_symm hHnormalInD
  have hcardD : Nat.card D = Nat.card H * Nat.card U := by
    have h := hcompUH.card_mul_card
    rw [rankThree_card_subgroupOf_eq U D hUleD, rankThree_card_subgroupOf_eq H D hHleD] at h
    simpa [Nat.mul_comm] using h.symm
  have hdisjHC : Disjoint H C :=
    theorem_11_3_H_disjoint_C_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11'
  have hHnormC : H ≤ Subgroup.normalizer (C : Set G) :=
    theorem_11_3_H_le_normalizer_C_of_eq H U C hCeq
  let HC : Subgroup G := H ⊔ C
  have hcompHC : (H.subgroupOf HC).IsComplement' (C.subgroupOf HC) := by
    dsimp [HC]
    exact theorem_11_3_sup_isComplement'_of_disjoint_le_normalizer H C hdisjHC hHnormC
  have hcardHC : Nat.card HC = Nat.card H * Nat.card C := by
    have h := hcompHC.card_mul_card
    dsimp [HC] at h ⊢
    rw [rankThree_card_subgroupOf_eq H (H ⊔ C) le_sup_left,
      rankThree_card_subgroupOf_eq C (H ⊔ C) le_sup_right] at h
    exact h.symm
  have hcardHCsub : Nat.card (HC.subgroupOf D) = Nat.card HC :=
    rankThree_card_subgroupOf_eq HC D hHC_le_D
  have hmulIndex : Nat.card HC * HC.relIndex D = Nat.card D := by
    rw [Subgroup.relIndex, ← hcardHCsub]
    exact (HC.subgroupOf D).card_mul_index
  have hcardCsub : Nat.card (C.subgroupOf U) = Nat.card C :=
    rankThree_card_subgroupOf_eq C U hC_le_U
  have hcardCIndex : Nat.card C * C.relIndex U = Nat.card U := by
    rw [Subgroup.relIndex, ← hcardCsub]
    exact (C.subgroupOf U).card_mul_index
  have hrelHC : HC.relIndex D = C.relIndex U := by
    have hmain : (Nat.card H * Nat.card C) * HC.relIndex D =
        (Nat.card H * Nat.card C) * C.relIndex U := by
      calc
        (Nat.card H * Nat.card C) * HC.relIndex D
            = Nat.card HC * HC.relIndex D := by rw [hcardHC]
        _ = Nat.card D := hmulIndex
        _ = Nat.card H * Nat.card U := hcardD
        _ = Nat.card H * (Nat.card C * C.relIndex U) := by rw [hcardCIndex]
        _ = (Nat.card H * Nat.card C) * C.relIndex U := by ac_rfl
    exact Nat.mul_left_cancel (Nat.mul_pos Nat.card_pos Nat.card_pos) hmain
  have hrelC_div : C.relIndex U = Nat.card U / Nat.card C :=
    Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt Nat.card_pos) hcardCIndex
  calc
    ((H ⊔ C).subgroupOf M).relIndex (derivedSubgroup M)
        = ((H ⊔ C).subgroupOf M).relIndex (D.subgroupOf M) := by
          dsimp [D]
          rw [section15_ambientDerived_subgroupOf_eq, ← Subgroup.derivedSeries_one]
    _ = HC.relIndex D := by
          dsimp [HC]
          exact Subgroup.relIndex_subgroupOf (H := H ⊔ C) (K := D) (L := M) hDleM
    _ = Nat.card U / Nat.card C := hrelHC.trans hrelC_div

/-- The source equality `|M : HC| = q * |U/C|` used to convert the PF `(6.2)`
real inequality in `(11.4)`. -/
private theorem theorem_11_4_relIndex_HC_top_eq_q_mul_card_U_div_card_C
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ((H ⊔ C).subgroupOf M).relIndex (⊤ : Subgroup M) =
        q * (Nat.card U / Nat.card C) := by
  intro h11
  have hHC_le_K :
      (H ⊔ C).subgroupOf M ≤ derivedSubgroup M :=
    theorem_11_3_HC_subgroupOf_le_derivedSubgroup_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hHC_K :
      ((H ⊔ C).subgroupOf M).relIndex (derivedSubgroup M) =
        Nat.card U / Nat.card C :=
    theorem_11_4_relIndex_HC_derived_eq_card_U_div_card_C
      M MF H U C H0 W1 W2 S τ p q h11
  have hK_top :
      (derivedSubgroup M).relIndex (⊤ : Subgroup M) = q :=
    theorem_11_3_derived_relIndex_top_eq_q_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  calc
    ((H ⊔ C).subgroupOf M).relIndex (⊤ : Subgroup M)
        = ((H ⊔ C).subgroupOf M).relIndex (derivedSubgroup M) *
            (derivedSubgroup M).relIndex (⊤ : Subgroup M) := by
          exact (Subgroup.relIndex_mul_relIndex
            ((H ⊔ C).subgroupOf M) (derivedSubgroup M) (⊤ : Subgroup M)
            hHC_le_K le_top).symm
    _ = (Nat.card U / Nat.card C) * q := by rw [hHC_K, hK_top]
    _ = q * (Nat.card U / Nat.card C) := Nat.mul_comm _ _

/-- Proof placeholder for `theorem_11_4_statement`. -/
public theorem theorem_11_4
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 H1 W1 W2 : Subgroup G)
    (S S1 : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      coherentNormalSubgroupData M H1 S S1 τ →
        2 * q * (Nat.card U / Nat.card C) ≥ H1.relIndex (ambientDerivedSubgroup M) - 1 := by
  classical
  intro h11 hdata
  rcases hdata with ⟨hH1normM, hH1ltD, hS1sub, hcohS1⟩
  let SH0C : Finset (Section1.ClassFunction M) :=
    S.filter fun χ => Section1.subgroupInKernel' χ ((H0 ⊔ C).subgroupOf M)
  have hH0H : H0 ≤ H :=
    theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hSH0C : section11Subfamily (H0 ⊔ C) S SH0C := by
    refine ⟨sup_le (hH0H.trans hHM) hCM, ?_⟩
    intro χ
    simp [SH0C]
  have hnotSH0C : ¬ Section6.coherentFamily SH0C τ :=
    theorem_11_3 M MF H U C H0 W1 W2 S SH0C τ p q h11 hSH0C
  have h61 : Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ :=
    theorem_11_3_sixOneData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hH1ltK : H1.subgroupOf M < derivedSubgroup M :=
    theorem_11_4_subgroupOf_lt_derivedSubgroup_of_lt_ambientDerived
      M H1 hH1ltD
  have hS1ind :
      Section6.inducedKernelFamily (derivedSubgroup M) (H1.subgroupOf M) S1 :=
    theorem_11_inducedKernelFamily_of_subfamily M H1 S S1 τ
      h61 hH1ltK.le hH1normM.2 hS1sub
  have hcoreNorm :
      ((H0 ⊔ C).subgroupOf M).Normal ∧
        ((H ⊔ C).subgroupOf M).Normal :=
    theorem_11_3_core_normalities_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHCK : (H ⊔ C).subgroupOf M ≤ derivedSubgroup M :=
    theorem_11_3_HC_subgroupOf_le_derivedSubgroup_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hH0CHC : (H0 ⊔ C).subgroupOf M ≤ (H ⊔ C).subgroupOf M :=
    theorem_11_3_H0C_subgroupOf_le_HC_subgroupOf M H C H0 hH0H
  have hH0CK : (H0 ⊔ C).subgroupOf M ≤ derivedSubgroup M := hH0CHC.trans hHCK
  have hSH0Cind :
      Section6.inducedKernelFamily (derivedSubgroup M) ((H0 ⊔ C).subgroupOf M) SH0C :=
    theorem_11_inducedKernelFamily_of_subfamily M (H0 ⊔ C) S SH0C τ
      h61 hH0CK hcoreNorm.1 hSH0C
  have hcentral :
      Section6.centralQuotientHypothesis (derivedSubgroup M)
        ((H0 ⊔ C).subgroupOf M)
        ((H ⊔ C).subgroupOf M)
        ((H ⊔ C).subgroupOf M) :=
    theorem_11_4_centralQuotientHypothesis_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hH0CltHC :
      (H0 ⊔ C).subgroupOf M < (H ⊔ C).subgroupOf M :=
    theorem_11_4_H0C_subgroupOf_lt_HC_subgroupOf_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hH0CltK :
      (H0 ⊔ C).subgroupOf M < derivedSubgroup M :=
    hH0CltHC.trans_le hHCK
  have hKsolv : Group.IsSolvable (derivedSubgroup M) :=
    theorem_11_3_derivedSubgroup_solvable_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hSH0Cne : SH0C.Nonempty := by
    rcases Section6.inducedKernelFamily_nonempty_of_solvable_proper
        hKsolv hcoreNorm.1 hH0CltK hSH0Cind with
      ⟨χ, hχ⟩
    exact ⟨χ, hχ⟩
  have hineqReal :
      (2 : ℝ) * (((H ⊔ C).subgroupOf M).relIndex (⊤ : Subgroup M) : ℝ) *
          Real.sqrt ((((H ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M) : ℕ) : ℝ) ≥
        (((H1.subgroupOf M).relIndex (derivedSubgroup M) : ℕ) : ℝ) - 1 := by
    exact (Section6.theorem_6_2
      (derivedSubgroup M)
      (H1.subgroupOf M)
      ((H0 ⊔ C).subgroupOf M)
      ((H ⊔ C).subgroupOf M)
      ((H ⊔ C).subgroupOf M)
      S S1 SH0C τ) h61 hS1ind hSH0Cind hH1normM.2 hH1ltK hcentral
        hcohS1 hSH0Cne hnotSH0C
  have hH1_rel :
      (H1.subgroupOf M).relIndex (derivedSubgroup M) =
        H1.relIndex (ambientDerivedSubgroup M) := by
    let D : Subgroup G := ambientDerivedSubgroup M
    have hDleM : D ≤ M := by
      dsimp [D]
      exact section15_ambientDerived_le (M := M)
    calc
      (H1.subgroupOf M).relIndex (derivedSubgroup M)
          = (H1.subgroupOf M).relIndex (D.subgroupOf M) := by
            dsimp [D]
            rw [section15_ambientDerived_subgroupOf_eq, ← Subgroup.derivedSeries_one]
      _ = H1.relIndex D := by
            exact Subgroup.relIndex_subgroupOf (H := H1) (K := D) (L := M) hDleM
      _ = H1.relIndex (ambientDerivedSubgroup M) := rfl
  have hH1_rel_comm :
      (H1.subgroupOf M).relIndex (_root_.commutator M) =
        H1.relIndex (ambientDerivedSubgroup M) := by
    rw [← Subgroup.derivedSeries_one]
    exact hH1_rel
  have hHC_top :
      ((H ⊔ C).subgroupOf M).relIndex (⊤ : Subgroup M) =
        q * (Nat.card U / Nat.card C) :=
    theorem_11_4_relIndex_HC_top_eq_q_mul_card_U_div_card_C
      M MF H U C H0 W1 W2 S τ p q h11
  have hHC_self :
      ((H ⊔ C).subgroupOf M).relIndex ((H ⊔ C).subgroupOf M) = 1 := by
    simp [Subgroup.relIndex]
  have hineqReal' :
      ((H1.relIndex (ambientDerivedSubgroup M) : ℕ) : ℝ) ≤
        (((2 * q * (Nat.card U / Nat.card C) : ℕ) : ℝ)) + 1 := by
    simpa [hHC_top, hHC_self, hH1_rel_comm, hH1_rel, derivedSubgroup, Nat.cast_mul,
      Nat.mul_assoc, mul_assoc, add_comm, add_left_comm, add_assoc]
      using hineqReal
  have hnat_le :
      H1.relIndex (ambientDerivedSubgroup M) ≤
        2 * q * (Nat.card U / Nat.card C) + 1 := by
    exact_mod_cast hineqReal'
  omega

/-- The PF `(8.5.a)` fitting-subgroup identity specializes in `(11.2)` to
`F(M) = HC`. -/
private theorem theorem_11_5_fitting_eq_HC_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section8FittingSubgroup M = H ⊔ C := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  have hfit : section8FittingSubgroup M = MF ⊔ subgroupCentralizerIn U MF :=
    Section8.theorem_8_5_a M MF U W1 W2 hPDef
  subst H
  simpa [hCeq] using hfit

/-- The source PF `(8.4.c)` and `(8.5.a)` inputs give the first containment
in PF `(11.5)`: `M'' ≤ HC`. -/
private theorem theorem_11_5_secondDerived_le_HC_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup (ambientDerivedSubgroup M) ≤ H ⊔ C := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMD, _hUleD, _hUnil,
      _hW1normU, _hcompDU, _hMFnotCyc, hSecond, hfitMF, _hfitD,
      _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
  have hSecondFit : section16SecondDerivedSubgroup M ≤ section8FittingSubgroup M := by
    rw [← hfitMF]
    exact hSecond
  have hfitHC : section8FittingSubgroup M = H ⊔ C :=
    theorem_11_5_fitting_eq_HC_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rw [hfitHC] at hSecondFit
  simpa [section16SecondDerivedSubgroup] using hSecondFit

/-- PF Definition `(8.4)` also supplies the source fact `W₂ ≤ M''`, used in
the fixed-point-free quotient step of `(11.5)`. -/
private theorem theorem_11_5_W2_le_secondDerived_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      W2 ≤ ambientDerivedSubgroup (ambientDerivedSubgroup M) := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMD, _hUleD, _hUnil,
      _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
      hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
  exact (le_inf_iff.mp hW2le).2


/-- The ambient second derived subgroup lies in `M`. -/
private theorem theorem_11_5_secondDerived_le_M
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G) :
    ambientDerivedSubgroup (ambientDerivedSubgroup M) ≤ M := by
  exact (section15_ambientDerived_le
    (G := G) (M := ambientDerivedSubgroup M)).trans
      (section15_ambientDerived_le (G := G) (M := M))

/-- The ambient second derived subgroup is normal in `M`.

This is the formal version of the source fact that `M''` is characteristic in
`M'` and `M'` is normal in `M`. -/
private theorem theorem_11_5_secondDerived_normalIn_M
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G) :
    section10NormalIn (ambientDerivedSubgroup (ambientDerivedSubgroup M)) M := by
  let D : Subgroup G := ambientDerivedSubgroup M
  let DD : Subgroup G := ambientDerivedSubgroup D
  have hDDleM : DD ≤ M := by
    dsimp [DD, D]
    exact theorem_11_5_secondDerived_le_M M
  refine ⟨by simpa [DD, D] using hDDleM, ?_⟩
  have hDnormInM : section10NormalIn D M := by
    dsimp [D]
    exact section12_normalIn_ambientDerivedSubgroup (E := M)
  have hMnormD : M ≤ Subgroup.normalizer (D : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hDnormInM.1).1 hDnormInM.2
  have hNormDnormDD :
      Subgroup.normalizer (D : Set G) ≤ Subgroup.normalizer (DD : Set G) := by
    dsimp [DD]
    simpa [ambientDerivedSubgroup] using
      (normalizer_le_normalizer_map_characteristic D
        (derivedSubgroup D))
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hDDleM).2
    (hMnormD.trans hNormDnormDD)

/-- A finite solvable nontrivial subgroup has proper ambient derived subgroup. -/
private theorem theorem_11_5_ambientDerived_lt_of_solvable_ne_bot
    {G : Type u}
    [Group G]
    [Finite G]
    (E : Subgroup G) :
    Group.IsSolvable E →
      E ≠ ⊥ →
        ambientDerivedSubgroup E < E := by
  intro hsolv hne
  classical
  have _ : Group.IsSolvable E := hsolv
  have : Nontrivial E := (Subgroup.nontrivial_iff_ne_bot (H := E)).2 hne
  have hDlt : derivedSubgroup E < (⊤ : Subgroup E) := by
    change Subgroup.derivedSeries E 1 < ⊤
    rw [Subgroup.derivedSeries_one]
    simpa [_root_.commutator] using
      Group.IsSolvable.commutator_lt_top_of_nontrivial (G := E)
  refine lt_of_le_of_ne section15_ambientDerived_le ?_
  intro hEq
  have hDtop : derivedSubgroup E = (⊤ : Subgroup E) := by
    have hsubtop : (ambientDerivedSubgroup E).subgroupOf E = ⊤ := by
      rw [hEq]
      exact Subgroup.subgroupOf_eq_top.2 le_rfl
    simpa [section15_ambientDerived_subgroupOf_eq] using hsubtop
  exact hDlt.ne hDtop

/-- In the active Type `P` context, the second derived subgroup is strictly
below the first derived subgroup. -/
private theorem theorem_11_5_secondDerived_lt_ambientDerived_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup (ambientDerivedSubgroup M) < ambientDerivedSubgroup M := by
  intro h11
  let D : Subgroup G := ambientDerivedSubgroup M
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hDsolv : Group.IsSolvable D := by
    dsimp [D]
    exact theorem_11_3_ambientDerived_solvable_of_typePDefinitionData M MF U W1 W2 hPDef
  have hDne : D ≠ ⊥ := by
    rcases hPDef with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMD, _hUleD, _hUnil,
        _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
        hW2le, _hW2cyc, hW2ne, _hcentW1, _hW0norm⟩
    intro hDbot
    have hW2leD : W2 ≤ D := by
      dsimp [D]
      exact (le_inf_iff.mp hW2le).2.trans section15_ambientDerived_le
    have hW2bot : W2 = ⊥ :=
      le_bot_iff.mp (by simpa [hDbot] using hW2leD)
    exact hW2ne hW2bot
  exact theorem_11_5_ambientDerived_lt_of_solvable_ne_bot D hDsolv hDne

/-- Transporting `M''` into `M` agrees with taking the ambient derived subgroup
of the internal subgroup `M'`. -/
private theorem theorem_11_5_secondDerived_subgroupOf_eq_ambientDerived_derived
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G) :
    ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M) =
      ambientDerivedSubgroup (derivedSubgroup M) := by
  let D : Subgroup G := ambientDerivedSubgroup M
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le
  have hDDleM : ambientDerivedSubgroup D ≤ M :=
    section15_ambientDerived_le.trans hDleM
  apply Subgroup.map_injective M.subtype_injective
  calc
    (((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).map M.subtype)
        = ambientDerivedSubgroup D := by
          dsimp [D]
          exact Subgroup.map_subgroupOf_eq_of_le hDDleM
    _ = ⁅D, D⁆ := section12_ambientDerivedSubgroup_eq_commutator
    _ = (⁅D.subgroupOf M, D.subgroupOf M⁆).map M.subtype := by
          exact (commutator_subgroupOf_map_eq M D D hDleM hDleM).symm
    _ = (⁅derivedSubgroup M, derivedSubgroup M⁆).map M.subtype := by
          rw [show D.subgroupOf M = derivedSubgroup M by
            dsimp [D]
            exact section15_ambientDerived_subgroupOf_eq]
    _ = (ambientDerivedSubgroup (derivedSubgroup M)).map M.subtype := by
          rw [section12_ambientDerivedSubgroup_eq_commutator]

/-- The quotient `M'/M''` is abelian. -/
private theorem theorem_11_5_secondDerived_quotient_commutative
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (hnorm : ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).Normal) :
    IsMulCommutative
      (derivedSubgroup M ⧸
        ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).subgroupOf
          (derivedSubgroup M)) := by
  let A : Subgroup M := (ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M
  let K : Subgroup M := derivedSubgroup M
  have hA_norm : A.Normal := by simpa [A] using hnorm
  have hA_eq : A = ambientDerivedSubgroup K := by
    dsimp [A, K]
    exact theorem_11_5_secondDerived_subgroupOf_eq_ambientDerived_derived M
  have : (A.subgroupOf K).Normal := hA_norm.subgroupOf K
  refine { is_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le
    (N := A.subgroupOf K)).2 ?_ |>.is_comm }
  rw [hA_eq]
  rw [section15_ambientDerived_subgroupOf_eq]
  exact le_rfl

/-- The canonical book subfamily `S(M'')`, expressed by filtering by the
subgroup-kernel condition. -/
private theorem theorem_11_5_secondDerived_filter_subfamily
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (S : Finset (Section1.ClassFunction M)) :
    section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S
      (by
        classical
        exact S.filter fun χ =>
          Section1.subgroupInKernel' χ
            ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M)) := by
  classical
  refine ⟨theorem_11_5_secondDerived_le_M M, ?_⟩
  intro χ
  simp

/-- A Section 11 subfamily is, in particular, a subset of the original family. -/
private theorem theorem_11_5_subfamily_subset
    {G : Type u}
    [Group G]
    [Finite G]
    {M H1 : Subgroup G}
    {S S1 : Finset (Section1.ClassFunction M)} :
    section11Subfamily H1 S S1 →
      S1 ⊆ S := by
  intro hsub χ hχ
  exact ((hsub.2 χ).mp hχ).1

/-- Any Section 11 subfamily `S(H₁)` is closed under complex conjugation once
the ambient family satisfies PF `(5.2.a)`, as provided by Hypothesis `(11.2)`. -/
private theorem theorem_11_5_subfamily_conjugate_closed_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 H1 : Subgroup G)
    (S S1 : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily H1 S S1 →
        ∀ χ : Section1.ClassFunction M,
          χ ∈ S1 → Section1.conjugateCharacter χ ∈ S1 := by
  intro h11 hsub χ hχ
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  rcases h10 with
    ⟨_hMmax, _htype10, _hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46,
      _hNotation10, h52⟩
  rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
  have hχS : χ ∈ S := ((hsub.2 χ).mp hχ).1
  have hχker : Section1.subgroupInKernel' χ (H1.subgroupOf M) :=
    ((hsub.2 χ).mp hχ).2
  have hconjS : Section1.conjugateCharacter χ ∈ S :=
    (h52a ⟨χ, hχS⟩).1
  have hconjKer :
      Section1.subgroupInKernel' (Section1.conjugateCharacter χ)
        (H1.subgroupOf M) :=
    (Section9.subgroupInKernel'_conjugateCharacter_iff_sec9 χ
      (H1.subgroupOf M)).2 hχker
  exact (hsub.2 (Section1.conjugateCharacter χ)).mpr ⟨hconjS, hconjKer⟩

/-- PF `(5.7)` as needed for `(11.5)`: once the subfamily `S(M'')` is
nonempty, closed under conjugation, and has equal degree, it is coherent. -/
private theorem theorem_11_5_coherentFamily_of_equal_degree_subfamily
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 H1 : Subgroup G)
    (S S1 : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily H1 S S1 →
        S1.Nonempty →
          (∀ χ : Section1.ClassFunction M,
            χ ∈ S1 → Section1.conjugateCharacter χ ∈ S1) →
            (∀ X Y : S1,
              Section1.degree (X : Section1.ClassFunction M) =
                Section1.degree (Y : Section1.ClassFunction M)) →
              Section6.coherentFamily S1 τ := by
  intro h11 hsub hne hclosed hdeg
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  rcases h10 with
    ⟨_hMmax, _htype10, _hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46,
      _hNotation10, h52⟩
  have hS1S : S1 ⊆ S := theorem_11_5_subfamily_subset hsub
  rcases Section5.hypothesis_5_2_statement_subset hS1S hne hclosed h52 with
    ⟨hsetup, R, h52a, h52b, h52c, h52d, h52e⟩
  exact Section5.theorem_5_7 S1 τ R hsetup h52a h52b h52c h52d h52e hdeg

/-- The canonical subfamily `S(M'')` is an induced-kernel family for the pair
`M'' ≤ M'`. -/
private theorem theorem_11_5_secondDerived_inducedKernelFamily_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd →
        Section6.inducedKernelFamily (derivedSubgroup M)
          ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M) Sdd := by
  intro h11 hsub
  have h61 : Section6.hypothesis_6_1_statement (derivedSubgroup M) S τ :=
    theorem_11_3_sixOneData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hlt : ambientDerivedSubgroup (ambientDerivedSubgroup M) < ambientDerivedSubgroup M :=
    theorem_11_5_secondDerived_lt_ambientDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hAK :
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M ≤
        derivedSubgroup M :=
    (theorem_11_4_subgroupOf_lt_derivedSubgroup_of_lt_ambientDerived M
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)) hlt).le
  have hnorm :
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).Normal :=
    (theorem_11_5_secondDerived_normalIn_M M).2
  exact theorem_11_inducedKernelFamily_of_subfamily M
    (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ h61 hAK hnorm hsub

/-- The subfamily `S(M'')` is nonempty. -/
private theorem theorem_11_5_secondDerived_subfamily_nonempty
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd →
        Sdd.Nonempty := by
  intro h11 hsub
  have hSdd : Section6.inducedKernelFamily (derivedSubgroup M)
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M) Sdd :=
    theorem_11_5_secondDerived_inducedKernelFamily_of_hypothesis
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hsub
  have hKsolv : Group.IsSolvable (derivedSubgroup M) :=
    theorem_11_3_derivedSubgroup_solvable_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hnorm :
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).Normal :=
    (theorem_11_5_secondDerived_normalIn_M M).2
  have hlt : ambientDerivedSubgroup (ambientDerivedSubgroup M) < ambientDerivedSubgroup M :=
    theorem_11_5_secondDerived_lt_ambientDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hAlt :
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M <
        derivedSubgroup M :=
    theorem_11_4_subgroupOf_lt_derivedSubgroup_of_lt_ambientDerived M
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)) hlt
  rcases Section6.inducedKernelFamily_nonempty_of_solvable_proper hKsolv hnorm hAlt hSdd with
    ⟨χ, hχ⟩
  exact ⟨χ, hχ⟩

/-- All members of `S(M'')` have the same degree because `M'/M''` is abelian. -/
private theorem theorem_11_5_secondDerived_subfamily_equal_degree
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd →
        ∀ X Y : Sdd,
          Section1.degree (X : Section1.ClassFunction M) =
            Section1.degree (Y : Section1.ClassFunction M) := by
  intro h11 hsub X Y
  have hSdd : Section6.inducedKernelFamily (derivedSubgroup M)
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M) Sdd :=
    theorem_11_5_secondDerived_inducedKernelFamily_of_hypothesis
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hsub
  have hnorm :
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).Normal :=
    (theorem_11_5_secondDerived_normalIn_M M).2
  have hcomm : IsMulCommutative
      (derivedSubgroup M ⧸
        ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).subgroupOf
          (derivedSubgroup M)) :=
    theorem_11_5_secondDerived_quotient_commutative M hnorm
  have hX := Section6.inducedKernelFamily_degree_eq_relIndex_of_quotient_commutative
    hSdd hnorm hcomm X.2
  have hY := Section6.inducedKernelFamily_degree_eq_relIndex_of_quotient_commutative
    hSdd hnorm hcomm Y.2
  exact hX.trans hY.symm

/-- The source line "Since `M'/M''` is abelian, `S(M'')` is coherent by
`(5.7)`." -/
private theorem theorem_11_5_coherent_secondDerived_subfamily
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd →
        Section6.coherentFamily Sdd τ := by
  intro h11 hsub
  have hne : Sdd.Nonempty :=
    theorem_11_5_secondDerived_subfamily_nonempty
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hsub
  have hclosed : ∀ χ : Section1.ClassFunction M,
      χ ∈ Sdd → Section1.conjugateCharacter χ ∈ Sdd :=
    theorem_11_5_subfamily_conjugate_closed_of_hypothesis M MF H U C H0 W1 W2
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ p q h11 hsub
  have hdeg : ∀ X Y : Sdd,
      Section1.degree (X : Section1.ClassFunction M) =
        Section1.degree (Y : Section1.ClassFunction M) :=
    theorem_11_5_secondDerived_subfamily_equal_degree
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hsub
  exact theorem_11_5_coherentFamily_of_equal_degree_subfamily M MF H U C H0 W1 W2
    (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ p q h11 hsub hne hclosed hdeg

/-- The coherent normal-subgroup package for applying `(11.4)` with
`H₁ = M''`. -/
private theorem theorem_11_5_coherentNormalSubgroupData_secondDerived
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd →
        coherentNormalSubgroupData M
          (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ := by
  intro h11 hsub
  exact ⟨theorem_11_5_secondDerived_normalIn_M M,
    theorem_11_5_secondDerived_lt_ambientDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11,
    hsub,
    theorem_11_5_coherent_secondDerived_subfamily
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hsub⟩

/-- Hypothesis `(11.2)` gives the ambient containment `HC ≤ M'`. -/
private theorem theorem_11_5_HC_le_ambientDerived_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H ⊔ C ≤ ambientDerivedSubgroup M := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, hHleD, hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  exact sup_le hHleD (hC_le_U.trans hUleD)

/-- The source factor `|HU:HC|` is `|U/C|`. -/
private theorem theorem_11_5_relIndex_HC_ambientDerived_eq_card_U_div_card_C
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (H ⊔ C).relIndex (ambientDerivedSubgroup M) =
        Nat.card U / Nat.card C := by
  intro h11
  let D : Subgroup G := ambientDerivedSubgroup M
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le (M := M)
  have hsub :
      ((H ⊔ C).subgroupOf M).relIndex (D.subgroupOf M) =
        (H ⊔ C).relIndex D := by
    exact Subgroup.relIndex_subgroupOf (H := H ⊔ C) (K := D) (L := M) hDleM
  have hinternal :
      ((H ⊔ C).subgroupOf M).relIndex (derivedSubgroup M) =
        Nat.card U / Nat.card C :=
    theorem_11_4_relIndex_HC_derived_eq_card_U_div_card_C
      M MF H U C H0 W1 W2 S τ p q h11
  calc
    (H ⊔ C).relIndex (ambientDerivedSubgroup M)
        = ((H ⊔ C).subgroupOf M).relIndex (D.subgroupOf M) := by
          dsimp [D]
          exact hsub.symm
    _ = ((H ⊔ C).subgroupOf M).relIndex (derivedSubgroup M) := by
          dsimp [D]
          rw [section15_ambientDerived_subgroupOf_eq, ← Subgroup.derivedSeries_one]
    _ = Nat.card U / Nat.card C := hinternal

/-- With `M'' ≤ HC ≤ M'`, the source index splits as
`|M':M''| = |HC:M''| * |M':HC|`. -/
private theorem theorem_11_5_relIndex_secondDerived_ambientDerived_eq_mul
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex
          (ambientDerivedSubgroup M) =
        (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) *
          (Nat.card U / Nat.card C) := by
  intro h11
  let D : Subgroup G := ambientDerivedSubgroup M
  let DD : Subgroup G := ambientDerivedSubgroup D
  let HC : Subgroup G := H ⊔ C
  have hDDHC : DD ≤ HC := by
    dsimp [DD, D, HC]
    exact theorem_11_5_secondDerived_le_HC_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hHCD : HC ≤ D := by
    dsimp [HC, D]
    exact theorem_11_5_HC_le_ambientDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hHCindex : HC.relIndex D = Nat.card U / Nat.card C := by
    dsimp [HC, D]
    exact theorem_11_5_relIndex_HC_ambientDerived_eq_card_U_div_card_C
      M MF H U C H0 W1 W2 S τ p q h11
  calc
    (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex
        (ambientDerivedSubgroup M)
        = DD.relIndex D := rfl
    _ = DD.relIndex HC * HC.relIndex D := by
          exact (Subgroup.relIndex_mul_relIndex DD HC D hDDHC hHCD).symm
    _ = DD.relIndex HC * (Nat.card U / Nat.card C) := by
          rw [hHCindex]

/-- The endpoint of PF `(11.5)`: once the fixed-point-free argument gives
`|HC:M''| = 1`, the already-proved containment `M'' ≤ HC` is equality. -/
private theorem theorem_11_5_eq_HC_of_secondDerived_relIndex_one
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) = 1 →
        ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C := by
  intro h11 hindex
  have hDDHC :
      ambientDerivedSubgroup (ambientDerivedSubgroup M) ≤ H ⊔ C :=
    theorem_11_5_secondDerived_le_HC_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  exact le_antisymm hDDHC ((Subgroup.relIndex_eq_one).1 hindex)

/-- Applying PF `(11.4)` to `H₁ = M''` once the coherent-normal package for
`S(M'')` has been built. -/
private theorem theorem_11_5_secondDerived_bound_of_coherentNormalSubgroupData
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      coherentNormalSubgroupData M
        (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ →
        2 * q * (Nat.card U / Nat.card C) ≥
          (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex
            (ambientDerivedSubgroup M) - 1 := by
  intro h11 hdata
  exact theorem_11_4 M MF H U C H0
    (ambientDerivedSubgroup (ambientDerivedSubgroup M)) W1 W2 S Sdd τ p q h11 hdata

/-- The `(11.4)` bound, after the source factorization
`|M':M''| = |HC:M''| |U:C|`. -/
private theorem theorem_11_5_secondDerived_HC_factor_bound
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S Sdd : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      coherentNormalSubgroupData M
        (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ →
        (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) *
            (Nat.card U / Nat.card C) ≤
          2 * q * (Nat.card U / Nat.card C) + 1 := by
  intro h11 hdata
  have hbound : 2 * q * (Nat.card U / Nat.card C) ≥
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex
        (ambientDerivedSubgroup M) - 1 :=
    theorem_11_5_secondDerived_bound_of_coherentNormalSubgroupData
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hdata
  have hmul : (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex
        (ambientDerivedSubgroup M) =
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) *
        (Nat.card U / Nat.card C) :=
    theorem_11_5_relIndex_secondDerived_ambientDerived_eq_mul
      M MF H U C H0 W1 W2 S τ p q h11
  rw [hmul] at hbound
  omega

/-- In the active `(11.2)` context, `C = C_U(H)` is a proper subgroup of `U`.
If equality held, then `U` would centralize `H`, contradicting the source
condition `¬[U,H] ≤ H₀`. -/
private theorem theorem_11_5_C_lt_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      C < U := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, hcomm, _hpW2, _hqW1, _hPDef⟩
  have hC_le_U : C ≤ U := by
    rw [hCeq]
    exact inf_le_left
  refine lt_of_le_of_ne hC_le_U ?_
  intro hCU
  have hC_le_cent : C ≤ Subgroup.centralizer (H : Set G) := by
    rw [hCeq]
    exact inf_le_right
  have hU_le_cent : U ≤ Subgroup.centralizer (H : Set G) := by
    simpa [hCU] using hC_le_cent
  have hcomm_bot : ⁅U, H⁆ = ⊥ :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := U) (H₂ := H)).2 hU_le_cent
  exact hcomm (by
    rw [hcomm_bot]
    exact bot_le)

/-- The source strict containment `C < U` gives the arithmetic fact
`1 < |U:C| = |U| / |C|`. -/
private theorem theorem_11_5_card_U_div_card_C_gt_one
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      1 < Nat.card U / Nat.card C := by
  intro h11
  have hCUlt : C < U :=
    theorem_11_5_C_lt_U_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hC_le_U : C ≤ U := hCUlt.le
  have hrel_gt : 1 < C.relIndex U := by
    have hpos : 0 < C.relIndex U := by
      dsimp [Subgroup.relIndex]
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hne : C.relIndex U ≠ 1 := by
      intro hrel
      have hUC : U ≤ C := (Subgroup.relIndex_eq_one).1 hrel
      exact hCUlt.not_ge hUC
    omega
  have hcardCsub : Nat.card (C.subgroupOf U) = Nat.card C :=
    rankThree_card_subgroupOf_eq C U hC_le_U
  have hcardCIndex : Nat.card C * C.relIndex U = Nat.card U := by
    rw [Subgroup.relIndex, ← hcardCsub]
    exact (C.subgroupOf U).card_mul_index
  have hrelC_div : C.relIndex U = Nat.card U / Nat.card C :=
    Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt Nat.card_pos) hcardCIndex
  rwa [← hrelC_div]

/-- Final arithmetic squeeze used in `(11.5)`: if a nontrivial index is at
least `2q + 1`, then the factor bound with a second factor greater than one
forces the index to be one. -/
private theorem theorem_11_5_arithmetic_index_eq_one
    {a b q : ℕ}
    (hb : 1 < b)
    (hbound : a * b ≤ 2 * q * b + 1)
    (hlower : a ≠ 1 → 2 * q + 1 ≤ a) :
    a = 1 := by
  by_contra hne
  have hge : 2 * q + 1 ≤ a := hlower hne
  have hle : (2 * q + 1) * b ≤ a * b := Nat.mul_le_mul_right b hge
  have hlt : 2 * q * b + 1 < (2 * q + 1) * b := by
    nlinarith
  omega

/-- If an ambient subgroup normalizes both `H` and `K`, then it preserves
`H.subgroupOf K` for the conjugation action on `K`. -/
private theorem theorem_11_5_isInvariant_subgroupOf_of_le_normalizer
    {G : Type u}
    [Group G]
    (R H K : Subgroup G)
    (hRnormK : R ≤ Subgroup.normalizer (K : Set G))
    (hRnormH : R ≤ Subgroup.normalizer (H : Set G)) :
    letI : Subgroup.Normalizes R K := ⟨hRnormK⟩
    IsInvariant R K (H.subgroupOf K) := by
  let : Subgroup.Normalizes R K := ⟨hRnormK⟩
  refine ⟨?_⟩
  intro r x
  constructor
  · intro hx
    have hxH : (x : G) ∈ H := hx
    have hmemH : (r : G) * (x : G) * (r : G)⁻¹ ∈ H :=
      ((Subgroup.mem_normalizer_iff.mp (hRnormH r.2) (x : G)).1 hxH)
    simpa [Subgroup.mem_subgroupOf, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
      hRnormK] using hmemH
  · intro hx
    have hxH : ((r : G) * (x : G) * (r : G)⁻¹) ∈ H := by
      simpa [Subgroup.mem_subgroupOf, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
        hRnormK] using hx
    exact ((Subgroup.mem_normalizer_iff.mp (hRnormH r.2) (x : G)).2 hxH)

/-- In the `(11.5)` context, `W₁` normalizes `HC`. -/
private theorem theorem_11_5_W1_le_normalizer_HC_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      W1 ≤ Subgroup.normalizer ((H ⊔ C : Subgroup G) : Set G) := by
  intro h11
  have hW1M : W1 ≤ M :=
    theorem_11_3_W1_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHCM : H ⊔ C ≤ M := sup_le hHM hCM
  have hHCnorm : ((H ⊔ C).subgroupOf M).Normal :=
    (theorem_11_3_core_normalities_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11).2
  have : ((H ⊔ C).subgroupOf M).Normal := hHCnorm
  have hMnormHC : M ≤ Subgroup.normalizer ((H ⊔ C : Subgroup G) : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHCM
  exact hW1M.trans hMnormHC

/-- In the `(11.5)` context, `W₁` normalizes the ambient second derived
subgroup `M''`. -/
private theorem theorem_11_5_W1_le_normalizer_secondDerived_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      W1 ≤ Subgroup.normalizer
        ((ambientDerivedSubgroup (ambientDerivedSubgroup M) : Subgroup G) : Set G) := by
  intro h11
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  have hW1M : W1 ≤ M :=
    theorem_11_3_W1_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hDDleM : DD ≤ M := by
    dsimp [DD]
    exact theorem_11_5_secondDerived_le_M M
  have hDDnormM : (DD.subgroupOf M).Normal := by
    dsimp [DD]
    exact (theorem_11_5_secondDerived_normalIn_M M).2
  have hMnormDD : M ≤ Subgroup.normalizer ((DD : Subgroup G) : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hDDleM).1 hDDnormM
  exact hW1M.trans hMnormDD

/-- The subgroup `M''` is normal in `HC` in the `(11.5)` context. -/
private theorem theorem_11_5_secondDerived_subgroupOf_HC_normal
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf (H ⊔ C)).Normal := by
  intro h11
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  let HC : Subgroup G := H ⊔ C
  have hDDHC : DD ≤ HC := by
    dsimp [DD, HC]
    exact theorem_11_5_secondDerived_le_HC_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hDDleM : DD ≤ M := by
    dsimp [DD]
    exact theorem_11_5_secondDerived_le_M M
  have hDDnormM : (DD.subgroupOf M).Normal := by
    dsimp [DD]
    exact (theorem_11_5_secondDerived_normalIn_M M).2
  have hMnormDD : M ≤ Subgroup.normalizer ((DD : Subgroup G) : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hDDleM).1 hDDnormM
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHCM : HC ≤ M := by
    dsimp [HC]
    exact sup_le hHM hCM
  have hHCnormDD : HC ≤ Subgroup.normalizer ((DD : Subgroup G) : Set G) :=
    hHCM.trans hMnormDD
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hDDHC).2 hHCnormDD

/-- The conjugation action of `W₁` on `HC` descends to `HC/M''`. -/
private theorem theorem_11_5_isInvariant_secondDerived_subgroupOf_HC
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q) :
    let HC : Subgroup G := H ⊔ C
    let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
    letI : Subgroup.Normalizes W1 HC :=
      ⟨by
        dsimp [HC]
        exact theorem_11_5_W1_le_normalizer_HC_of_hypothesis
          M MF H U C H0 W1 W2 S τ p q h11⟩
    IsInvariant W1 HC (DD.subgroupOf HC) := by
  let HC : Subgroup G := H ⊔ C
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  have hW1normHC : W1 ≤ Subgroup.normalizer ((HC : Subgroup G) : Set G) := by
    dsimp [HC]
    exact theorem_11_5_W1_le_normalizer_HC_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hW1normDD : W1 ≤ Subgroup.normalizer ((DD : Subgroup G) : Set G) := by
    dsimp [DD]
    exact theorem_11_5_W1_le_normalizer_secondDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  exact theorem_11_5_isInvariant_subgroupOf_of_le_normalizer W1 DD HC hW1normHC hW1normDD

/-- The quotient `HC/M''` has cardinality equal to the relative index
`|HC:M''|`. -/
private theorem theorem_11_5_secondDerived_HC_quotient_card_eq_relIndex
    {G : Type u}
    [Group G]
    [Finite G]
    (M H C : Subgroup G) :
    let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
    let HC : Subgroup G := H ⊔ C
    Nat.card (HC ⧸ DD.subgroupOf HC) = DD.relIndex HC := by
  intro DD HC
  rw [← Subgroup.index_eq_card]
  rfl

/-- The subgroup `HC` is solvable in the `(11.5)` context, because its
transport into `M` is nilpotent. -/
private theorem theorem_11_5_HC_solvable_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Group.IsSolvable ↥(H ⊔ C) := by
  intro h11
  have hHCnilM : Group.IsNilpotent ((H ⊔ C).subgroupOf M) :=
    theorem_11_3_HC_nilpotent_subgroupOf_M_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHCM : H ⊔ C ≤ M := sup_le hHM hCM
  let eM : ((H ⊔ C).subgroupOf M) ≃* ↥(H ⊔ C) :=
    Subgroup.subgroupOfEquivOfLe hHCM
  have : Group.IsNilpotent ((H ⊔ C).subgroupOf M) := hHCnilM
  have hHCnil : Group.IsNilpotent ↥(H ⊔ C) := Group.nilpotent_of_mulEquiv eM
  have : Group.IsNilpotent ↥(H ⊔ C) := hHCnil
  exact inferInstance

/-- In the `(11.5)` context, the acting group `W₁` has order coprime to
`HC`. -/
private theorem theorem_11_5_W1_card_coprime_HC_card_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Nat.Coprime (Nat.card W1) (Nat.card ↥(H ⊔ C)) := by
  intro h11
  let D : Subgroup G := ambientDerivedSubgroup M
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, hW1hall, hcompMW1, _hUleD, _hUnil,
      _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
      _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
  rcases hW1hall with ⟨hW1M_hall, hHallW1M⟩
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le
  have hDnormalM : (D.subgroupOf M).Normal := by
    dsimp [D]
    exact (section12_normalIn_ambientDerivedSubgroup (E := M)).2
  have hDnormalInM : section10NormalIn D M := ⟨hDleM, hDnormalM⟩
  have hDcompW1 : (D.subgroupOf M).IsComplement' (W1.subgroupOf M) :=
    theorem_11_3_complementIn_left_normal_isComplement'
      (D := M) (K := D) (L := W1)
      (by simpa [D] using hcompMW1) hDnormalInM
  have hW1index : (W1.subgroupOf M).index = Nat.card D := by
    have hidx := hDcompW1.index_eq_card
    rw [rankThree_card_subgroupOf_eq D M hDleM] at hidx
    exact hidx
  have hW1cardSub : Nat.card (W1.subgroupOf M) = Nat.card W1 :=
    rankThree_card_subgroupOf_eq W1 M hW1M_hall
  have hcopD : Nat.Coprime (Nat.card W1) (Nat.card D) := by
    have hcopSub : Nat.Coprime (Nat.card (W1.subgroupOf M)) (Nat.card D) := by
      simpa [Nat.card_eq_fintype_card, hW1index] using hHallW1M.card_coprime_index
    rw [hW1cardSub] at hcopSub
    exact hcopSub
  have hHCD : H ⊔ C ≤ D := by
    dsimp [D]
    exact theorem_11_5_HC_le_ambientDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hHCcardDvdD : Nat.card ↥(H ⊔ C) ∣ Nat.card D := by
    have hsub_dvd : Nat.card (((H ⊔ C).subgroupOf D)) ∣ Nat.card D :=
      Subgroup.card_subgroup_dvd_card ((H ⊔ C).subgroupOf D)
    rwa [rankThree_card_subgroupOf_eq (H ⊔ C) D hHCD] at hsub_dvd
  exact Nat.Coprime.of_dvd_right hHCcardDvdD hcopD

/-- In the `(11.5)` context, all `W₁`-fixed points in `HC` already lie in
`M''`. -/
private theorem theorem_11_5_fixedPointSubgroup_HC_le_secondDerived
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q) →
      let HC : Subgroup G := H ⊔ C
      let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
      letI : Subgroup.Normalizes W1 HC :=
        ⟨by
          dsimp [HC]
          exact theorem_11_5_W1_le_normalizer_HC_of_hypothesis
            M MF H U C H0 W1 W2 S τ p q h11⟩
      fixedPointSubgroup W1 HC ≤ DD.subgroupOf HC := by
  intro h11
  let HC : Subgroup G := H ⊔ C
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  have hW1normHC : W1 ≤ Subgroup.normalizer ((HC : Subgroup G) : Set G) := by
    dsimp [HC]
    exact theorem_11_5_W1_le_normalizer_HC_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  let : Subgroup.Normalizes W1 HC := ⟨hW1normHC⟩
  dsimp
  intro x hxfix
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil,
      _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
      _hW2leInf, _hW2cyc, _hW2ne, hcentW1, _hhatNorm⟩
  rcases Subgroup.ne_bot_iff_exists_ne_one.mp hW1ne with ⟨w, hw_ne⟩
  let wG : G := (w : G)
  have hwW1 : wG ∈ W1 := w.property
  have hwG_ne : wG ≠ 1 := by
    intro hw
    apply hw_ne
    exact Subtype.ext hw
  have hxHC : (x : G) ∈ HC := x.property
  have hxD : (x : G) ∈ ambientDerivedSubgroup M :=
    theorem_11_5_HC_le_ambientDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 hxHC
  have hxfix_w : w • x = x := by
    simpa using hxfix w
  have hxconj : wG * (x : G) * wG⁻¹ = (x : G) := by
    simpa [wG, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe] using
      congrArg Subtype.val hxfix_w
  have hxcomm : (x : G) * wG = wG * (x : G) := by
    have hmul := congrArg (fun t : G => t * wG) hxconj
    simpa [wG, mul_assoc] using hmul.symm
  have hxcent : (x : G) ∈ elementCentralizerIn (ambientDerivedSubgroup M) wG := by
    refine ⟨hxD, ?_⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr hxcomm
  have hxW2 : (x : G) ∈ W2 := by
    simpa [hcentW1 wG hwW1 hwG_ne] using hxcent
  have hW2DD : W2 ≤ DD := by
    dsimp [DD]
    exact theorem_11_5_W2_le_secondDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  simpa [Subgroup.mem_subgroupOf] using hW2DD hxW2

/-- The fixed-point-free quotient action gives the divisibility
`q ∣ |HC:M''| - 1`. -/
private theorem theorem_11_5_fixedPointFree_index_dvd
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      q ∣ (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) - 1 := by
  intro h11
  classical
  let HC : Subgroup G := H ⊔ C
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  have hW1normHC : W1 ≤ Subgroup.normalizer ((HC : Subgroup G) : Set G) := by
    dsimp [HC]
    exact theorem_11_5_W1_le_normalizer_HC_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  let : Subgroup.Normalizes W1 HC := ⟨hW1normHC⟩
  have hDDnorm : (DD.subgroupOf HC).Normal := by
    dsimp [DD, HC]
    exact theorem_11_5_secondDerived_subgroupOf_HC_normal
      M MF H U C H0 W1 W2 S τ p q h11
  let : (DD.subgroupOf HC).Normal := hDDnorm
  have hInv : IsInvariant W1 HC (DD.subgroupOf HC) := by
    dsimp [DD, HC]
    exact theorem_11_5_isInvariant_secondDerived_subgroupOf_HC
      M MF H U C H0 W1 W2 S τ p q h11
  let : MulDistribMulAction W1 (HC ⧸ DD.subgroupOf HC) :=
    quotientMulDistribMulAction (A := W1) (G := HC) (DD.subgroupOf HC) hInv
  let : MulAction.QuotientAction W1 (DD.subgroupOf HC) :=
    quotientAction_of_isInvariant (A := W1) (DD.subgroupOf HC) hInv
  have hHCsolv : Group.IsSolvable HC := by
    dsimp [HC]
    exact theorem_11_5_HC_solvable_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hcop : Nat.Coprime (Nat.card W1) (Nat.card HC) := by
    dsimp [HC]
    exact theorem_11_5_W1_card_coprime_HC_card_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hfix_le : fixedPointSubgroup W1 HC ≤ DD.subgroupOf HC := by
    dsimp [DD, HC]
    exact theorem_11_5_fixedPointSubgroup_HC_le_secondDerived
      M MF H U C H0 W1 W2 S τ p q h11
  have hfix_map_bot :
      (fixedPointSubgroup W1 HC).map (QuotientGroup.mk' (DD.subgroupOf HC)) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hfix_le
  have hfix_quot_eq :
      fixedPointSubgroup W1 (HC ⧸ DD.subgroupOf HC) =
        (fixedPointSubgroup W1 HC).map (QuotientGroup.mk' (DD.subgroupOf HC)) :=
    fixedPointSubgroup_quotient_eq_map_of_solvable_coprime_action
      (G := HC) (A := W1) hHCsolv hcop (π := (∅ : Set Nat.Primes))
      (DD.subgroupOf HC) hInv
  have hfix_quot_bot : fixedPointSubgroup W1 (HC ⧸ DD.subgroupOf HC) = ⊥ := by
    rw [hfix_quot_eq, hfix_map_bot]
  have hqprime : Nat.Prime q :=
    (theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).2.1
  have : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef⟩
    exact hqW1
  have hW1card : Nat.card W1 = q := hqW1.symm
  have hfree :
      ∀ a : W1, a ≠ 1 → ∀ x : HC ⧸ DD.subgroupOf HC, a • x = x → x = 1 := by
    intro a ha x hax
    have hxfix : x ∈ fixedPointSubgroup W1 (HC ⧸ DD.subgroupOf HC) := by
      change ∀ b : W1, b • x = x
      intro b
      have hbz : b ∈ Subgroup.zpowers a :=
        mem_zpowers_of_prime_card (G := W1) (p := q) hW1card
          (g := a) (g' := b) ha
      rcases (Subgroup.mem_zpowers_iff.mp hbz) with ⟨k, hk⟩
      have hxfixa : x ∈ MulAction.fixedBy (HC ⧸ DD.subgroupOf HC) a := by
        rw [MulAction.mem_fixedBy]
        exact hax
      have hxpow := MulAction.mem_fixedBy_zpow hxfixa k
      rw [MulAction.mem_fixedBy] at hxpow
      simpa [hk] using hxpow
    have hxbot : x ∈ (⊥ : Subgroup (HC ⧸ DD.subgroupOf HC)) := by
      simpa [hfix_quot_bot] using hxfix
    simpa using hxbot
  have hdvd :
      Nat.card W1 ∣ Nat.card (HC ⧸ DD.subgroupOf HC) - 1 :=
    Glauberman.Dickson.h826_card_actor_dvd_group_card_sub_one
      (A := W1) (E := HC ⧸ DD.subgroupOf HC) hfree
  have hcardQuot : Nat.card (HC ⧸ DD.subgroupOf HC) = DD.relIndex HC := by
    dsimp [DD, HC]
    exact theorem_11_5_secondDerived_HC_quotient_card_eq_relIndex M H C
  have hW1cardFintype : Fintype.card W1 = q := by
    simpa [Nat.card_eq_fintype_card] using hW1card
  have hcardQuotFintype :
      Fintype.card (HC ⧸ DD.subgroupOf HC) = DD.relIndex HC := by
    simpa [Nat.card_eq_fintype_card] using hcardQuot
  simpa [Nat.card_eq_fintype_card, hW1cardFintype, hcardQuotFintype, DD, HC] using hdvd

/-- Source oddness input for the quotient `HC/M''`, inherited from oddness of
the ambient subgroup `M` in the PF `(11.2)` data. -/
private theorem theorem_11_5_fixedPointFree_index_odd
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) ≠ 1 →
        Odd ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C)) := by
  intro h11 _hne
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  let HC : Subgroup G := H ⊔ C
  have hModd : Odd (Nat.card M) := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, hOddAnd92⟩
    exact hOddAnd92.1
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCM : C ≤ M :=
    theorem_11_3_C_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHCM : HC ≤ M := by
    dsimp [HC]
    exact sup_le hHM hCM
  have hHCodd : Odd (Nat.card HC) :=
    Odd.of_dvd_nat hModd (Subgroup.card_dvd_of_le hHCM)
  have hquotOdd : Odd (Nat.card (HC ⧸ DD.subgroupOf HC)) :=
    Odd.of_dvd_nat hHCodd (Subgroup.card_quotient_dvd_card (s := DD.subgroupOf HC))
  have hcard : Nat.card (HC ⧸ DD.subgroupOf HC) = DD.relIndex HC := by
    dsimp [DD, HC]
    exact theorem_11_5_secondDerived_HC_quotient_card_eq_relIndex M H C
  rw [hcard] at hquotOdd
  exact hquotOdd

/-- The remaining group-action output needed for the lower-bound step: when
`HC/M''` is nontrivial, its order is odd and congruent to `1` modulo `q`.

The proof must use the fixed-point-free action of `W₁` on `HC/M''` coming from
PF `(8.4.d)`, together with the odd-order source data for this quotient. -/
private theorem theorem_11_5_fixedPointFree_index_odd_and_dvd
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) ≠ 1 →
        Odd ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C)) ∧
          q ∣ (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) - 1 := by
  intro h11 hne
  exact ⟨theorem_11_5_fixedPointFree_index_odd
      M MF H U C H0 W1 W2 S τ p q h11 hne,
    theorem_11_5_fixedPointFree_index_dvd
      M MF H U C H0 W1 W2 S τ p q h11⟩

/-- The remaining fixed-point-free quotient-cardinality lower bound in PF
`(11.5)`: if `HC/M''` is nontrivial, then its order is at least `2q + 1`.

This is now a pure arithmetic consequence of the fixed-point-free quotient
output isolated in `theorem_11_5_fixedPointFree_index_odd_and_dvd`. -/
private theorem theorem_11_5_fixedPointFree_index_lower_bound
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) ≠ 1 →
        2 * q + 1 ≤
          (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) := by
  intro h11 hne
  let DD : Subgroup G := ambientDerivedSubgroup (ambientDerivedSubgroup M)
  let HC : Subgroup G := H ⊔ C
  have hodd_dvd :
      Odd (DD.relIndex HC) ∧ q ∣ DD.relIndex HC - 1 := by
    dsimp [DD, HC]
    exact theorem_11_5_fixedPointFree_index_odd_and_dvd
      M MF H U C H0 W1 W2 S τ p q h11 hne
  have hindex_pos : 0 < DD.relIndex HC := by
    have hcard :
        Nat.card (HC ⧸ DD.subgroupOf HC) = DD.relIndex HC :=
      theorem_11_5_secondDerived_HC_quotient_card_eq_relIndex M H C
    rw [← hcard]
    exact Nat.card_pos
  have hindex_gt : 1 < DD.relIndex HC := by
    have hne0 : DD.relIndex HC ≠ 0 := Nat.ne_of_gt hindex_pos
    have hne1 : DD.relIndex HC ≠ 1 := by
      simpa [DD, HC] using hne
    omega
  have hqodd : Odd q :=
    (theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).2.2.2.1
  exact odd_divisor_sub_one_lower_bound
    hqodd hodd_dvd.1 hindex_gt hodd_dvd.2

/-- The remaining fixed-point-free quotient action step in PF `(11.5)`.

The source uses PF `(8.4.d)` to make the action of `W₁` on `HC/M''`
fixed-point-free, then combines that with the preceding factor bound to force
`|HC:M''| = 1`. -/
private theorem theorem_11_5_fixedPointFree_index_one
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) *
          (Nat.card U / Nat.card C) ≤
        2 * q * (Nat.card U / Nat.card C) + 1 →
        (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) = 1 := by
  intro h11 hbound
  exact theorem_11_5_arithmetic_index_eq_one
    (a := (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C))
    (b := Nat.card U / Nat.card C)
    (q := q)
    (theorem_11_5_card_U_div_card_C_gt_one M MF H U C H0 W1 W2 S τ p q h11)
    hbound
    (theorem_11_5_fixedPointFree_index_lower_bound M MF H U C H0 W1 W2 S τ p q h11)

/-- Proof of `theorem_11_5_statement`, reduced to the fixed-point-free
cardinality collapse. -/
public theorem theorem_11_5
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C := by
  intro h11
  classical
  let Sdd : Finset (Section1.ClassFunction M) :=
    S.filter fun χ =>
      Section1.subgroupInKernel' χ
        ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M)
  have hsub : section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd :=
    theorem_11_5_secondDerived_filter_subfamily M S
  have hdata : coherentNormalSubgroupData M
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S Sdd τ :=
    theorem_11_5_coherentNormalSubgroupData_secondDerived
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hsub
  have hbound :
      (ambientDerivedSubgroup (ambientDerivedSubgroup M)).relIndex (H ⊔ C) *
          (Nat.card U / Nat.card C) ≤
        2 * q * (Nat.card U / Nat.card C) + 1 :=
    theorem_11_5_secondDerived_HC_factor_bound
      M MF H U C H0 W1 W2 S Sdd τ p q h11 hdata
  exact theorem_11_5_eq_HC_of_secondDerived_relIndex_one
    M MF H U C H0 W1 W2 S τ p q h11
    (theorem_11_5_fixedPointFree_index_one M MF H U C H0 W1 W2 S τ p q h11 hbound)

/-- In Hypothesis `(11.2)`, the book subfamily `S(HC)` is nonempty. This is
the nonemptiness part of the `(11.5)` proof after identifying `M'' = HC`. -/
public theorem section11Subfamily_H_sup_C_nonempty_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SHC : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        SHC.Nonempty := by
  intro h11 hSHC
  have hDD : ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C :=
    theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11
  have hSHCdd :
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S SHC := by
    simpa [hDD] using hSHC
  exact theorem_11_5_secondDerived_subfamily_nonempty
    M MF H U C H0 W1 W2 S SHC τ p q h11 hSHCdd

/-- The PF `(8.5.b)` endpoint used in `(11.6)`: the derived subgroup of `U`
lies in `C = C_U(H)`. -/
private theorem theorem_11_6_ambientDerived_U_le_C_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup U ≤ C := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  have hcomm_le_cent :
      (_root_.commutator U).map U.subtype ≤ Subgroup.centralizer (MF : Set G) :=
    (Section8.theorem_8_5_b M MF U W1 W2 hPDef).1
  rw [hCeq, hHMF]
  intro x hx
  have hxU : x ∈ U := section15_ambientDerived_le hx
  have hxcomm : x ∈ (_root_.commutator U).map U.subtype := by
    rw [Subgroup.map_subtype_commutator, ← section12_ambientDerivedSubgroup_eq_commutator]
    exact hx
  exact ⟨hxU, hcomm_le_cent hxcomm⟩

/-- The elementary-abelian quotient in Hypothesis `(11.2)` gives the source
containment `H' ≤ H0` used in `(11.6)`. -/
private theorem theorem_11_6_ambientDerived_H_le_H0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup H ≤ H0 := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  rcases hquot with ⟨hH0Hnorm, _hne, hElem⟩
  have : (H0.subgroupOf H).Normal := hH0Hnorm
  have : IsElementaryAbelian p (H ⧸ H0.subgroupOf H) := hElem
  have hcommQ : Std.Commutative (· * · : H ⧸ H0.subgroupOf H → _ → _) := by
    infer_instance
  have hcommQ' : IsMulCommutative (H ⧸ H0.subgroupOf H) := ⟨hcommQ⟩
  have hcomm_le : commutator H ≤ H0.subgroupOf H :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le
      (G := H) (N := H0.subgroupOf H)).1 hcommQ'
  intro x hx
  have hxH : x ∈ H := section15_ambientDerived_le hx
  have hxsub' : (⟨x, hxH⟩ : H) ∈ (ambientDerivedSubgroup H).subgroupOf H := by
    exact hx
  have hxsub : (⟨x, hxH⟩ : H) ∈ commutator H := by
    rw [section15_ambientDerived_subgroupOf_eq] at hxsub'
    rw [← Subgroup.derivedSeries_one]
    exact hxsub'
  have hxH0sub : (⟨x, hxH⟩ : H) ∈ H0.subgroupOf H := hcomm_le hxsub
  exact Subgroup.mem_subgroupOf.mp hxH0sub

/-- Hypothesis `(11.2)` defines `C` as the centralizer of `H` inside `U`, so
`C ≤ U`. -/
private theorem theorem_11_6_C_le_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      C ≤ U := by
  intro h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
  rw [hCeq]
  exact inf_le_left

/-- The first containment in the final line of `(11.6)`: PF `(11.5)` gives
`C ≤ M''`. -/
private theorem theorem_11_6_C_le_secondDerived_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      C ≤ ambientDerivedSubgroup (ambientDerivedSubgroup M) := by
  intro h11
  have hDD : ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C :=
    theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11
  rw [hDD]
  exact le_sup_right

/-- The derived-subgroup algebra in the source line
`M'' ∩ U ≤ (H U') ∩ U`: first, `M''` lies in `H U'`. -/
private theorem theorem_11_6_secondDerived_le_H_sup_ambientDerived_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ambientDerivedSubgroup (ambientDerivedSubgroup M) ≤ H ⊔ ambientDerivedSubgroup U := by
  intro h11
  classical
  let D : Subgroup G := ambientDerivedSubgroup M
  have hHleD : H ≤ D := by
    dsimp [D]
    rcases h11 with
      ⟨_h10, _hHMF, _htype, hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
    exact hHleD
  have hUleD : U ≤ D := by
    dsimp [D]
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
    exact hUleD
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le (M := M)
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHnormM : (H.subgroupOf M).Normal :=
    theorem_11_3_H_normal_subgroupOf_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hMnormH : M ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHM
  have hDnormH : D ≤ Subgroup.normalizer (H : Set G) := hDleM.trans hMnormH
  have hHnormD : (H.subgroupOf D).Normal := by
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hHleD).2 hDnormH
  have hD_eq_HU : D = H ⊔ U := by
    dsimp [D]
    exact theorem_11_3_ambientDerived_eq_H_sup_U_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hsup_local : H.subgroupOf D ⊔ U.subgroupOf D = ⊤ := by
    calc
      H.subgroupOf D ⊔ U.subgroupOf D = (H ⊔ U).subgroupOf D := by
        symm
        exact Subgroup.subgroupOf_sup (A := H) (A' := U) (B := D) hHleD hUleD
      _ = D.subgroupOf D := by rw [← hD_eq_HU]
      _ = ⊤ := by simp
  have hderD :
      derivedSubgroup D ≤ H.subgroupOf D ⊔ ⁅U.subgroupOf D, U.subgroupOf D⁆ := by
    let : (H.subgroupOf D).Normal := hHnormD
    exact lemma_6_5_derived_le_sup_commutator hsup_local
  have hmap_le :
      (H.subgroupOf D ⊔ ⁅U.subgroupOf D, U.subgroupOf D⁆).map D.subtype ≤
        H ⊔ ambientDerivedSubgroup U := by
    rw [Subgroup.map_sup]
    refine sup_le ?_ ?_
    · rw [Subgroup.map_subgroupOf_eq_of_le hHleD]
      exact le_sup_left
    · have hcomm_map :
          (⁅U.subgroupOf D, U.subgroupOf D⁆).map D.subtype = ⁅U, U⁆ := by
        exact commutator_subgroupOf_map_eq D U U hUleD hUleD
      rw [hcomm_map, ← section12_ambientDerivedSubgroup_eq_commutator]
      exact le_sup_right
  intro x hx
  have hxD : x ∈ D := section15_ambientDerived_le hx
  let xD : D := ⟨x, hxD⟩
  have hxsub : xD ∈ (ambientDerivedSubgroup D).subgroupOf D := by
    exact hx
  have hxder : xD ∈ derivedSubgroup D := by
    simpa [section15_ambientDerived_subgroupOf_eq, derivedSubgroup,
      Subgroup.derivedSeries_one] using hxsub
  have hxjoin : xD ∈ H.subgroupOf D ⊔ ⁅U.subgroupOf D, U.subgroupOf D⁆ :=
    hderD hxder
  have hxmap :
      (xD : G) ∈
        (H.subgroupOf D ⊔ ⁅U.subgroupOf D, U.subgroupOf D⁆).map D.subtype :=
    Subgroup.mem_map_of_mem D.subtype hxjoin
  exact hmap_le hxmap

/-- The reverse endpoint containment in `(11.6)`: from `C ≤ M'' ∩ U` and
`M'' ≤ H U'`, the Type `P` disjointness of `H` and `U` gives `C ≤ U'`. -/
private theorem theorem_11_6_C_le_ambientDerived_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      C ≤ ambientDerivedSubgroup U := by
  intro h11
  classical
  let D : Subgroup G := ambientDerivedSubgroup M
  let K : Subgroup G := ambientDerivedSubgroup U
  have hHleD : H ≤ D := by
    dsimp [D]
    rcases h11 with
      ⟨_h10, _hHMF, _htype, hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
    exact hHleD
  have hUleD : U ≤ D := by
    dsimp [D]
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef⟩
    exact hUleD
  have hKleU : K ≤ U := by
    dsimp [K]
    exact section15_ambientDerived_le (M := U)
  have hKleD : K ≤ D := hKleU.trans hUleD
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le (M := M)
  have hHM : H ≤ M :=
    theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hHnormM : (H.subgroupOf M).Normal :=
    theorem_11_3_H_normal_subgroupOf_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hMnormH : M ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHM
  have hDnormH : D ≤ Subgroup.normalizer (H : Set G) := hDleM.trans hMnormH
  have hHnormD : (H.subgroupOf D).Normal := by
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hHleD).2 hDnormH
  have hdisjD : Disjoint (H.subgroupOf D) (U.subgroupOf D) := by
    rcases h11 with
      ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, hPDef, _hModd⟩
    rcases hPDef with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, _hW1normU,
        hcomp, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
        _hW2ne, _hcentW1, _hW0norm⟩
    have hcompH : section12ComplementIn D H U := by
      dsimp [D]
      simpa [hHMF] using hcomp
    rw [Subgroup.disjoint_def]
    intro y hyH hyU
    apply Subtype.ext
    have hyInf : (y : G) ∈ H ⊓ U :=
      ⟨by simpa [Subgroup.mem_subgroupOf] using hyH,
        by simpa [Subgroup.mem_subgroupOf] using hyU⟩
    simpa using hcompH.2.2.2.le_bot hyInf
  intro x hxC
  have hxDD : x ∈ ambientDerivedSubgroup D := by
    dsimp [D]
    exact theorem_11_6_C_le_secondDerived_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 hxC
  have hxD : x ∈ D := section15_ambientDerived_le hxDD
  have hxU : x ∈ U :=
    theorem_11_6_C_le_U_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11 hxC
  have hxHUprime : x ∈ H ⊔ K := by
    dsimp [K]
    exact theorem_11_6_secondDerived_le_H_sup_ambientDerived_U_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 hxDD
  let xD : D := ⟨x, hxD⟩
  have hxHUprimeD : xD ∈ H.subgroupOf D ⊔ K.subgroupOf D := by
    rw [show H.subgroupOf D ⊔ K.subgroupOf D = (H ⊔ K).subgroupOf D by
      symm
      exact Subgroup.subgroupOf_sup (A := H) (A' := K) (B := D) hHleD hKleD]
    exact hxHUprime
  let : (H.subgroupOf D).Normal := hHnormD
  rcases (Subgroup.mem_sup_of_normal_left
      (s := H.subgroupOf D) (t := K.subgroupOf D) (x := xD)).1 hxHUprimeD with
    ⟨hD, hhH, kD, hkK, hmul⟩
  have hxUsubD : xD ∈ U.subgroupOf D := by
    exact hxU
  have hkUsubD : kD ∈ U.subgroupOf D := by
    exact hKleU (Subgroup.mem_subgroupOf.mp hkK)
  have hhUsubD : hD ∈ U.subgroupOf D := by
    have h_eq : hD = xD * kD⁻¹ := by
      rw [← hmul]
      group
    rw [h_eq]
    exact (U.subgroupOf D).mul_mem hxUsubD ((U.subgroupOf D).inv_mem hkUsubD)
  have hhbot : hD ∈ (⊥ : Subgroup D) := by
    have hhInf : hD ∈ H.subgroupOf D ⊓ U.subgroupOf D := ⟨hhH, hhUsubD⟩
    simpa [hdisjD.eq_bot] using hhInf
  have hh_one : hD = 1 := by
    simpa using hhbot
  have hxD_eq_kD : xD = kD := by
    rw [← hmul, hh_one, one_mul]
  have hxKsub : xD ∈ K.subgroupOf D := by
    simpa [hxD_eq_kD] using hkK
  exact Subgroup.mem_subgroupOf.mp hxKsub

/-- The final endpoint equality in `(11.6)`, combining `C ≤ U'` with the
PF `(8.5.b)` containment `U' ≤ C`. -/
private theorem theorem_11_6_C_eq_ambientDerived_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      C = ambientDerivedSubgroup U := by
  intro h11
  exact le_antisymm
    (theorem_11_6_C_le_ambientDerived_U_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)
    (theorem_11_6_ambientDerived_U_le_C_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)

/-- Source bridge for the PF `(9.6)` plus `(9.1)` step in `(11.6)`.

The intended route is: PF `(9.6)` gives `C_{H0}(W1) = 1`, and PF `(9.1)`,
applied to the Frobenius action of `U W1` on `H0`, then gives
`C_{H0}(U) = H0`. -/
private theorem theorem_11_6_le_centralizer_right_of_left_eq
    {G : Type u}
    [Group G]
    (U H : Subgroup G) :
    subgroupCentralizerIn H U = H →
      U ≤ subgroupCentralizerIn U H := by
  intro hcentral x hxU
  refine ⟨hxU, ?_⟩
  change x ∈ Subgroup.centralizer (H : Set G)
  rw [Subgroup.mem_centralizer_iff]
  intro y hyH
  have hyCU : y ∈ subgroupCentralizerIn H U := by
    simpa [hcentral] using hyH
  have hyCentU : y ∈ Subgroup.centralizer (U : Set G) := by
    simpa [subgroupCentralizerIn] using hyCU.2
  exact (hyCentU x hxU).symm

/-- Source bridge for the PF `(9.1)` cardinal identity used in `(11.6)`. -/
private theorem theorem_11_6_frobeniusActionData_H0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.frobeniusActionData (U ⊔ W1) U W1 H0 := by
  intro h11
  have h92 : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
    theorem_11_hypothesis_9_2_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases Section9.theorem_9_3_source_action_and_branch_facts_sec9
      M MF U W1 W2 q h92 with
    ⟨hFrobMF, _hII, _hIIIIV⟩
  rcases hFrobMF with ⟨hcomp, hfrob, _hMFnorm, _hMFsolv, hcopMF⟩
  refine ⟨hcomp, hfrob, ?_, ?_, ?_⟩
  · have hUEleM : U ⊔ W1 ≤ M := by
      exact sup_le
        (theorem_11_3_U_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11)
        (theorem_11_3_W1_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11)
    have hH0normM : section10NormalIn H0 M := by
      rcases h11 with
        ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, hH0normM,
          _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
      exact hH0normM
    exact hUEleM.trans
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hH0normM.1).1 hH0normM.2)
  · have hH0H : H0 ≤ H :=
      theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
    have hHnil : Group.IsNilpotent H :=
      theorem_11_3_H_nilpotent_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
    have hH0sub_nil : Group.IsNilpotent (H0.subgroupOf H) := by
      have : Group.IsNilpotent H := hHnil
      infer_instance
    have hH0nil : Group.IsNilpotent H0 :=
      Group.nilpotent_of_mulEquiv (G := H0.subgroupOf H) (G' := H0)
        (Subgroup.subgroupOfEquivOfLe hH0H)
    have : Group.IsNilpotent H0 := hH0nil
    exact (inferInstance : Group.IsSolvable H0)
  · have hH0MF : H0 ≤ MF := by
      have hH0H : H0 ≤ H :=
        theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
      rcases h11 with ⟨_h10, hHMF, _rest⟩
      simpa [hHMF] using hH0H
    exact Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_le hH0MF) hcopMF

private theorem theorem_11_6_nineOne_card_H0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Nat.card (subgroupCentralizerIn H0 (U ⊔ W1)) ^ Nat.card W1 * Nat.card H0 =
        Nat.card (subgroupCentralizerIn H0 W1) ^ Nat.card W1 *
          Nat.card (subgroupCentralizerIn H0 U) := by
  intro h11
  exact Section9.theorem_9_1_source_core_sec9 (U ⊔ W1) U W1 H0
    (theorem_11_6_frobeniusActionData_H0_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)

/-- PF `(9.3)` restricts the `W1`-fixed subgroup in `MF` to `W2`; hence the
`W1`-fixed subgroup in `H0` lies in `H0 ∩ W2`. -/
private theorem theorem_11_6_subgroupCentralizerIn_H0_W1_le_inf_W2_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      subgroupCentralizerIn H0 W1 ≤ H0 ⊓ W2 := by
  intro h11 x hx
  have hxParts :
      x ∈ H0 ∧ x ∈ Subgroup.centralizer (W1 : Set G) := by
    simpa [subgroupCentralizerIn] using hx
  have hH0MF : H0 ≤ MF := by
    have hH0H : H0 ≤ H :=
      theorem_11_3_H0_le_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
    rcases h11 with ⟨_h10, hHMF, _rest⟩
    simpa [hHMF] using hH0H
  have h92 : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
    theorem_11_hypothesis_9_2_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hCW1MF : subgroupCentralizerIn MF W1 = W2 :=
    Section9.subgroupCentralizerIn_W1_eq_W2_of_hypothesis_9_2_sec9
      M MF U W1 W2 q h92
  have hxMF : x ∈ subgroupCentralizerIn MF W1 := by
    simpa [subgroupCentralizerIn] using And.intro (hH0MF hxParts.1) hxParts.2
  exact ⟨hxParts.1, by simpa [hCW1MF] using hxMF⟩


/-- Source bridge for the PF `(9.6)` fixed-point input used in `(11.6)`. -/
private theorem theorem_11_6_subgroupCentralizerIn_H0_W1_eq_bot_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      subgroupCentralizerIn H0 W1 = ⊥ := by
  intro h11
  apply le_antisymm
  · exact (theorem_11_6_subgroupCentralizerIn_H0_W1_le_inf_W2_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).trans
        (by rw [theorem_11_pf96_H0_inf_W2_eq_bot_of_hypothesis
          M MF H U C H0 W1 W2 S τ p q h11])
  · exact bot_le

private theorem theorem_11_6_U_le_centralizer_H0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      U ≤ subgroupCentralizerIn U H0 := by
  intro h11
  have hcard :
      Nat.card (subgroupCentralizerIn H0 (U ⊔ W1)) ^ Nat.card W1 * Nat.card H0 =
        Nat.card (subgroupCentralizerIn H0 W1) ^ Nat.card W1 *
          Nat.card (subgroupCentralizerIn H0 U) :=
    theorem_11_6_nineOne_card_H0_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hCW1 : subgroupCentralizerIn H0 W1 = ⊥ :=
    theorem_11_6_subgroupCentralizerIn_H0_W1_eq_bot_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hCU : subgroupCentralizerIn H0 U = H0 :=
    Section9.theorem_9_1_centralizes_of_fixed_points_trivial_sec9
      U W1 H0 hcard hCW1
  exact theorem_11_6_le_centralizer_right_of_left_eq U H0 hCU

/-- In the PF `(11.6)` context, `U` acts by conjugation on `H`. -/
private theorem theorem_11_6_U_le_normalizer_H_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      U ≤ Subgroup.normalizer (H : Set G) := by
  intro h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, h92⟩
  rcases Section9.theorem_9_3_action_normalizes_and_solvable_sec9
      M MF U W1 W2 q h92 with
    ⟨hUW1normMF, _hsolvMF⟩
  rw [hHMF]
  exact le_sup_left.trans hUW1normMF

/-- The formal BG Proposition 1.6(d) setup for the action of `U` on the
abelianization `H/H'` in PF `(11.6)`. The remaining source work is the
contradiction excluding a nontrivial fixed factor. -/
private theorem theorem_11_6_fixedPointSubgroup_quotient_commutator_isCompl_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hUnormH : U ≤ Subgroup.normalizer (H : Set G)) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      IsCompl (fixedPointSubgroup U (H ⧸ commutator H))
        (commutatorAction (A := U) (G := H ⧸ commutator H)) := by
  intro h11
  classical
  let : Subgroup.Normalizes U H := ⟨hUnormH⟩
  let hcommInv : IsInvariant U H (commutator H) :=
    isInvariant_of_characteristic (A := U) (G := H) (commutator H)
  let : MulDistribMulAction U (H ⧸ commutator H) :=
    quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, h92⟩
  have hHnil : Group.IsNilpotent H :=
    theorem_11_3_H_nilpotent_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q
      ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, h92⟩
  have : Group.IsNilpotent H := hHnil
  have _ : Group.IsSolvable H := by infer_instance
  have hsolvQ : Group.IsSolvable (H ⧸ commutator H) := by
    infer_instance
  have hcopMFUW1 : Nat.Coprime (Nat.card MF) (Nat.card (U ⊔ W1 : Subgroup G)) :=
    Section9.nat_card_MF_coprime_U_sup_W1_of_hypothesis_9_2_sec9
      M MF U W1 W2 q h92
  have hcopMFU : Nat.Coprime (Nat.card MF) (Nat.card U) :=
    hcopMFUW1.coprime_dvd_right (Subgroup.card_dvd_of_le le_sup_left)
  have hcopUH : Nat.Coprime (Nat.card U) (Nat.card H) := by
    simpa [hHMF] using hcopMFU.symm
  have hquot_dvd : Nat.card (H ⧸ commutator H) ∣ Nat.card H :=
    Subgroup.card_quotient_dvd_card (s := commutator H)
  have hcopUQ : Nat.Coprime (Nat.card U) (Nat.card (H ⧸ commutator H)) :=
    Nat.Coprime.of_dvd_right hquot_dvd hcopUH
  have hQcomm : IsMulCommutative (H ⧸ commutator H) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le
      (N := commutator H)).mpr le_rfl
  exact isCompl_fixedPointSubgroup_commutatorAction_of_solvable_coprime_of_isMulCommutative
    (G := H ⧸ commutator H) (A := U) hsolvQ hcopUQ hQcomm

/-- If the action commutator subgroup is all of `H`, then the induced action
on the abelianization `H/H'` is also generated by action commutators. -/
private theorem theorem_11_6_commutatorAction_quotient_commutator_eq_top
    {H A : Type u}
    [Group H]
    [Finite H]
    [Group A]
    [MulDistribMulAction A H]
    (hcommTop : commutatorAction (A := A) (G := H) = ⊤)
    (hcommInv : IsInvariant A H (commutator H)) :
    letI : MulDistribMulAction A (H ⧸ commutator H) :=
      quotientMulDistribMulAction (A := A) (G := H) (commutator H) hcommInv
    commutatorAction (A := A) (G := H ⧸ commutator H) = ⊤ := by
  classical
  let : MulAction.QuotientAction A (commutator H) :=
    quotientAction_of_isInvariant (A := A) (commutator H) hcommInv
  let : MulDistribMulAction A (H ⧸ commutator H) :=
    quotientMulDistribMulAction (A := A) (G := H) (commutator H) hcommInv
  let qcomm : H →* (H ⧸ commutator H) := QuotientGroup.mk' (commutator H)
  have hmap_top :
      (commutatorAction (A := A) (G := H)).map qcomm = ⊤ := by
    rw [hcommTop]
    simpa [qcomm] using
      (Subgroup.map_top_of_surjective (f := QuotientGroup.mk' (commutator H))
        (QuotientGroup.mk'_surjective (N := commutator H)))
  have hmap_le :
      (commutatorAction (A := A) (G := H)).map qcomm ≤
        commutatorAction (A := A) (G := H ⧸ commutator H) := by
    let S : Set H := {x : H | ∃ a : A, ∃ h : H, x = h⁻¹ * (a • h)}
    let T : Set (H ⧸ commutator H) :=
      {x : H ⧸ commutator H | ∃ a : A, ∃ h : H ⧸ commutator H,
        x = h⁻¹ * (a • h)}
    have hS : commutatorAction (A := A) (G := H) = Subgroup.closure S := by
      simpa [S] using (commutatorAction_eq_closure (G := H) (A := A))
    have hT :
        commutatorAction (A := A) (G := H ⧸ commutator H) = Subgroup.closure T := by
      simpa [T] using
        (commutatorAction_eq_closure (G := H ⧸ commutator H) (A := A))
    rw [hS, hT]
    have hmap :
        (Subgroup.closure S).map qcomm = Subgroup.closure (qcomm '' S) := by
      simpa [qcomm] using (MonoidHom.map_closure (f := qcomm) S)
    rw [hmap]
    refine (Subgroup.closure_le (K := Subgroup.closure T)).2 ?_
    intro x hx
    rcases hx with ⟨y, hyS, rfl⟩
    rcases hyS with ⟨a, h, rfl⟩
    refine Subgroup.subset_closure ?_
    refine ⟨a, qcomm h, ?_⟩
    simp [qcomm]
  apply top_unique
  simpa [hmap_top] using hmap_le

/-- PF `(11.5)` puts `H` inside the derived subgroup of `M' = H U`; BG
Lemma 6.3(a.1) then gives `H = [H,U]`, equivalently the `U`-commutator
action on `H` is all of `H`. -/
private theorem theorem_11_6_commutatorAction_H_eq_top_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hUnormH : U ≤ Subgroup.normalizer (H : Set G)) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      commutatorAction (A := U) (G := H) = ⊤ := by
  intro h11
  classical
  let D : Subgroup G := ambientDerivedSubgroup M
  let : Subgroup.Normalizes U H := ⟨hUnormH⟩
  have hHleD : H ≤ D := by
    dsimp [D]
    rcases h11 with
      ⟨_h10, _hHMF, _htype, hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hHleD
  have hUleD : U ≤ D := by
    dsimp [D]
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hUleD
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le (M := M)
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hDsolv : Group.IsSolvable D := by
    dsimp [D]
    exact theorem_11_3_ambientDerived_solvable_of_typePDefinitionData M MF U W1 W2 hPDef
  let _ : Group.IsSolvable D := hDsolv
  have hHMF : H = MF := by
    rcases h11 with
      ⟨_h10, hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hHMF
  have hHnormM : (H.subgroupOf M).Normal :=
    theorem_11_3_H_normal_subgroupOf_M_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hMnormH : M ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf
      (theorem_11_3_H_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11)
  have hDnormH : D ≤ Subgroup.normalizer (H : Set G) := hDleM.trans hMnormH
  have hHnormD : (H.subgroupOf D).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hHleD).2 hDnormH
  let : (H.subgroupOf D).Normal := hHnormD
  have hHnormalInD : section10NormalIn H D := ⟨hHleD, hHnormD⟩
  have hcompH : section12ComplementIn D H U := by
    dsimp [D]
    rcases hPDef with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil, _hW1normU,
        hcomp, _hMFnotCyc, _hSecond, _hfit_eq, _hfit_leD, _hW2le, _hW2cyc,
        _hW2ne, _hcentW1, _hW0norm⟩
    simpa [hHMF] using hcomp
  have hcompHD : (H.subgroupOf D).IsComplement' (U.subgroupOf D) :=
    theorem_11_3_complementIn_left_normal_isComplement' hcompH hHnormalInD
  have hMFleD : MF ≤ D := by
    simpa [hHMF] using hHleD
  have hHallHD : IsHallSubgroup (subgroupPrimeSet H) (H.subgroupOf D) := by
    have hHallMF :
        IsHallSubgroup (subgroupPrimeSet MF) (MF.subgroupOf D) :=
      Section8.typeP_mf_hallSubgroup_in_intermediate
        (M := M) (MF := MF) (D := D) hPDef.1 hMFleD hDleM
    simpa [hHMF] using hHallMF
  have hHleDerivedD : H.subgroupOf D ≤ derivedSubgroup D := by
    intro x hxH
    have hDD_eq : ambientDerivedSubgroup D = H ⊔ C := by
      dsimp [D]
      exact theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11
    have hxDD_G : ((x : D) : G) ∈ ambientDerivedSubgroup D := by
      rw [hDD_eq]
      exact Subgroup.mem_sup_left (by simpa [Subgroup.mem_subgroupOf] using hxH)
    have hxDD_D : (x : D) ∈ (ambientDerivedSubgroup D).subgroupOf D := by
      simpa [Subgroup.mem_subgroupOf] using hxDD_G
    simpa [section15_ambientDerived_subgroupOf_eq, derivedSubgroup,
      Subgroup.derivedSeries_one] using hxDD_D
  have hlocal_comm :
      H.subgroupOf D = ⁅H.subgroupOf D, U.subgroupOf D⁆ :=
    lemma_6_3_a_1 (G := D) (H := H.subgroupOf D) (K := U.subgroupOf D)
      ⟨subgroupPrimeSet H, hHallHD⟩ hcompHD.isCompl hHleDerivedD
  have hcomm_map :
      (⁅H.subgroupOf D, U.subgroupOf D⁆).map D.subtype = ⁅H, U⁆ := by
    simpa [D] using
      (commutator_subgroupOf_map_eq (S := D) (H := U) (R := H) hUleD hHleD)
  have hH_map : (H.subgroupOf D).map D.subtype = H := by
    exact Subgroup.map_subgroupOf_eq_of_le hHleD
  have hcommHU_eq : ⁅H, U⁆ = H := by
    calc
      ⁅H, U⁆ = (⁅H.subgroupOf D, U.subgroupOf D⁆).map D.subtype := hcomm_map.symm
      _ = (H.subgroupOf D).map D.subtype := by rw [← hlocal_comm]
      _ = H := hH_map
  have hcomm_action_map :
      (commutatorAction (A := U) (G := H)).map H.subtype = ⁅H, U⁆ := by
    simpa using commutatorAction_subgroup_conj_map_eq_commutator H U hUnormH
  have htop_map : (⊤ : Subgroup H).map H.subtype = H := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, by simp, rfl⟩
  apply (Subgroup.map_injective H.subtype_injective)
  calc
    (commutatorAction (A := U) (G := H)).map H.subtype = ⁅H, U⁆ :=
      hcomm_action_map
    _ = H := hcommHU_eq
    _ = (⊤ : Subgroup H).map H.subtype := htop_map.symm

/-- The exact remaining source containment after BG Proposition 1.6(d): PF
`(11.5)` should force every `U`-fixed point in `H/H'` to lie in
`[H/H', U]`. Otherwise the complementary fixed factor would give a
prime-order quotient of `M'/H'`. -/
private theorem theorem_11_6_fixedPointSubgroup_le_commutatorAction_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hUnormH : U ≤ Subgroup.normalizer (H : Set G)) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      fixedPointSubgroup U (H ⧸ commutator H) ≤
        commutatorAction (A := U) (G := H ⧸ commutator H) := by
  intro h11
  classical
  let : Subgroup.Normalizes U H := ⟨hUnormH⟩
  let hcommInv : IsInvariant U H (commutator H) :=
    isInvariant_of_characteristic (A := U) (G := H) (commutator H)
  let : MulDistribMulAction U (H ⧸ commutator H) :=
    quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
  change fixedPointSubgroup U (H ⧸ commutator H) ≤
    commutatorAction (A := U) (G := H ⧸ commutator H)
  have hcommTop : commutatorAction (A := U) (G := H) = ⊤ :=
    theorem_11_6_commutatorAction_H_eq_top_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hUnormH h11
  have hcommQTop :
      commutatorAction (A := U) (G := H ⧸ commutator H) = ⊤ :=
    theorem_11_6_commutatorAction_quotient_commutator_eq_top
      (H := H) (A := U) hcommTop hcommInv
  rw [hcommQTop]
  exact le_top

/-- Once the PF `(11.5)` source containment puts the fixed subgroup inside the
action commutator subgroup, the BG Proposition 1.6(d) complement makes the
fixed subgroup trivial. -/
private theorem theorem_11_6_fixedPointSubgroup_quotient_commutator_eq_bot_of_complement_contradiction
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hUnormH : U ≤ Subgroup.normalizer (H : Set G))
    (hcompl :
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      IsCompl (fixedPointSubgroup U (H ⧸ commutator H))
        (commutatorAction (A := U) (G := H ⧸ commutator H))) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      fixedPointSubgroup U (H ⧸ commutator H) = ⊥ := by
  intro h11
  classical
  let : Subgroup.Normalizes U H := ⟨hUnormH⟩
  let hcommInv : IsInvariant U H (commutator H) :=
    isInvariant_of_characteristic (A := U) (G := H) (commutator H)
  let : MulDistribMulAction U (H ⧸ commutator H) :=
    quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
  have hle :
      fixedPointSubgroup U (H ⧸ commutator H) ≤
        commutatorAction (A := U) (G := H ⧸ commutator H) :=
    theorem_11_6_fixedPointSubgroup_le_commutatorAction_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hUnormH h11
  apply le_antisymm
  · intro x hx
    have hxinf :
        x ∈ fixedPointSubgroup U (H ⧸ commutator H) ⊓
          commutatorAction (A := U) (G := H ⧸ commutator H) :=
      ⟨hx, hle hx⟩
    simpa [hcompl.inf_eq_bot] using hxinf
  · exact bot_le

/-- The source contradiction in the BG Proposition 1.6(d) branch of
PF `(11.6)`: `U` has no nontrivial fixed point on the abelianization `H/H'`.

The text obtains this from the decomposition
`H/H' = C_{H/H'}(U) × [H/H', U]`; a nontrivial fixed factor would give a
quotient of `M'/H'` of order `p`, contradicting PF `(11.5)`. -/
private theorem theorem_11_6_fixedPointSubgroup_quotient_commutator_eq_bot_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (hUnormH : U ≤ Subgroup.normalizer (H : Set G)) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      fixedPointSubgroup U (H ⧸ commutator H) = ⊥ := by
  intro h11
  have hcompl :
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      IsCompl (fixedPointSubgroup U (H ⧸ commutator H))
        (commutatorAction (A := U) (G := H ⧸ commutator H)) :=
    theorem_11_6_fixedPointSubgroup_quotient_commutator_isCompl_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hUnormH h11
  exact theorem_11_6_fixedPointSubgroup_quotient_commutator_eq_bot_of_complement_contradiction
    M MF H U C H0 W1 W2 S τ p q hUnormH hcompl h11

/-- If `U` centralizes `H0` and fixes no nontrivial element of the
abelianization `H/H'`, then `H0 ≤ H'`. -/
private theorem theorem_11_6_H0_le_ambientDerived_H_of_fixedPointSubgroup_bot
    {G : Type u}
    [Group G]
    [Finite G]
    (H U H0 : Subgroup G)
    (hH0H : H0 ≤ H)
    (hUcent : U ≤ subgroupCentralizerIn U H0)
    (hUnormH : U ≤ Subgroup.normalizer (H : Set G))
    (hfixBot :
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      fixedPointSubgroup U (H ⧸ commutator H) = ⊥) :
    H0 ≤ ambientDerivedSubgroup H := by
  classical
  let : Subgroup.Normalizes U H := ⟨hUnormH⟩
  let hcommInv : IsInvariant U H (commutator H) :=
    isInvariant_of_characteristic (A := U) (G := H) (commutator H)
  let : MulDistribMulAction U (H ⧸ commutator H) :=
    quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
  let : MulAction.QuotientAction U (commutator H) :=
    quotientAction_of_isInvariant (A := U) (G := H) (commutator H) hcommInv
  intro x hxH0
  have hxH : x ∈ H := hH0H hxH0
  let xH : H := ⟨x, hxH⟩
  have hxfix :
      QuotientGroup.mk' (commutator H) xH ∈
        fixedPointSubgroup U (H ⧸ commutator H) := by
    rw [FixedPoints.mem_subgroup]
    intro u
    have huCent : (u : G) ∈ Subgroup.centralizer (H0 : Set G) :=
      (hUcent u.property).2
    have hcommute : (u : G) * x = x * (u : G) :=
      (Subgroup.mem_centralizer_iff.mp huCent x hxH0).symm
    have hsmulG :
        ((u • xH : H) : G) = (u : G) * (xH : G) * (u : G)⁻¹ := by
      simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]
    have hsmul_eq : u • xH = xH := by
      apply Subtype.ext
      rw [hsmulG]
      change (u : G) * x * (u : G)⁻¹ = x
      calc
        (u : G) * x * (u : G)⁻¹ = x * (u : G) * (u : G)⁻¹ := by
          rw [hcommute]
        _ = x := by simp [mul_assoc]
    calc
      u • QuotientGroup.mk' (commutator H) xH =
          QuotientGroup.mk' (commutator H) (u • xH) := by
            simp
      _ = QuotientGroup.mk' (commutator H) xH := by rw [hsmul_eq]
  have hxbot :
      QuotientGroup.mk' (commutator H) xH ∈
        (⊥ : Subgroup (H ⧸ commutator H)) := by
    simpa [hfixBot] using hxfix
  have hxqone : QuotientGroup.mk' (commutator H) xH = 1 :=
    Subgroup.mem_bot.mp hxbot
  have hxcomm : xH ∈ commutator H := by
    have hmem : xH / 1 ∈ commutator H :=
      (QuotientGroup.eq_iff_div_mem).1 (by simpa using hxqone)
    simpa using hmem
  have hxsub : xH ∈ (ambientDerivedSubgroup H).subgroupOf H := by
    rw [section15_ambientDerived_subgroupOf_eq]
    change xH ∈ Subgroup.derivedSeries H 1
    rw [Subgroup.derivedSeries_one]
    exact hxcomm
  exact hxsub

/-- Source bridge for the hard direction `H0 ≤ H'` in PF `(11.6)`.

The text applies BG Proposition 1.6(d) to the action on `H/H'` and uses
PF `(11.5)` to rule out a nontrivial fixed-point factor. -/
private theorem theorem_11_6_H0_le_ambientDerived_H_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≤ ambientDerivedSubgroup H := by
  intro h11
  have hH0H : H0 ≤ H := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hH0H
  have hUcent : U ≤ subgroupCentralizerIn U H0 :=
    theorem_11_6_U_le_centralizer_H0_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hUnormH : U ≤ Subgroup.normalizer (H : Set G) :=
    theorem_11_6_U_le_normalizer_H_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hfixBot :
      letI : Subgroup.Normalizes U H := ⟨hUnormH⟩
      let hcommInv : IsInvariant U H (commutator H) :=
        isInvariant_of_characteristic (A := U) (G := H) (commutator H)
      letI : MulDistribMulAction U (H ⧸ commutator H) :=
        quotientMulDistribMulAction (A := U) (G := H) (commutator H) hcommInv
      fixedPointSubgroup U (H ⧸ commutator H) = ⊥ :=
    theorem_11_6_fixedPointSubgroup_quotient_commutator_eq_bot_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hUnormH h11
  exact theorem_11_6_H0_le_ambientDerived_H_of_fixedPointSubgroup_bot
    H U H0 hH0H hUcent hUnormH hfixBot

/-- The equality `H0 = H'` in PF `(11.6)`, after isolating the source bridge
for the hard containment. -/
private theorem theorem_11_6_H0_eq_ambientDerived_H_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 = ambientDerivedSubgroup H := by
  intro h11
  exact le_antisymm
    (theorem_11_6_H0_le_ambientDerived_H_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)
    (theorem_11_6_ambientDerived_H_le_H0_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)

/-- The first assertion in PF `(11.6)`, after the hard source bridge
`H0 = H'` has been isolated.

The elementary-abelian quotient `H/H0` becomes the abelianization quotient
`H/H'`; since `H` is nilpotent, the PF `(6.5.b)` p-core argument then makes
`H` a `p`-group. -/
private theorem theorem_11_6_isPGroup_H_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      IsPGroup p H := by
  intro h11
  have h11Full := h11
  have hH0eq : H0 = ambientDerivedSubgroup H :=
    theorem_11_6_H0_eq_ambientDerived_H_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases hquot with ⟨hH0normH, _hne, hElem⟩
  let : Fact p.Prime := ⟨hp⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  have hHnil : Group.IsNilpotent H :=
    theorem_11_3_H_nilpotent_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11Full
  have hH0sub_eq : H0.subgroupOf H = commutator H := by
    rw [hH0eq]
    exact (section15_ambientDerived_subgroupOf_eq (G := G) (M := H)).trans
      (Subgroup.derivedSeries_one H)
  have hQp0 : IsPGroup p (H ⧸ H0.subgroupOf H) := by
    exact IsElementaryAbelian.isPGroup p (H ⧸ H0.subgroupOf H)
  let e : H ⧸ H0.subgroupOf H ≃* H ⧸ commutator H :=
    QuotientGroup.quotientMulEquivOfEq hH0sub_eq
  have hQp : IsPGroup p (H ⧸ commutator H) := hQp0.of_equiv e
  exact Section6.isPGroup_of_nilpotent_quotient_commutator_isPGroup hHnil hQp

/-- Proof of `theorem_11_6_statement`, reduced to the remaining source
bridges for the first three assertions. -/
public theorem theorem_11_6
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      IsPGroup p H ∧
        U ≤ subgroupCentralizerIn U H0 ∧
        H0 = ambientDerivedSubgroup H ∧
        C = ambientDerivedSubgroup U := by
  intro h11
  exact ⟨theorem_11_6_isPGroup_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11,
    theorem_11_6_U_le_centralizer_H0_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11,
    theorem_11_6_H0_eq_ambientDerived_H_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11,
    theorem_11_6_C_eq_ambientDerived_U_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11⟩

/-- Elementary-abelian structure transports across a multiplicative equivalence. -/
public theorem theorem_11_7_isElementaryAbelian_of_equiv
    {A : Type u} {B : Type u} [Group A] [Group B]
    (p : ℕ)
    (e : A ≃* B) :
    IsElementaryAbelian p A →
      IsElementaryAbelian p B := by
  intro hElem
  let : IsElementaryAbelian p A := hElem
  refine
    { toIsMulCommutative := { is_comm := Std.Commutative.mk ?_ }
      exponent_dvd_p := ?_ }
  · intro a b
    have hcomm : e.symm a * e.symm b = e.symm b * e.symm a :=
      IsMulCommutative.is_comm.comm (e.symm a) (e.symm b)
    apply_fun e at hcomm
    simpa [e.map_mul] using hcomm
  · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
    intro x
    have hxsrc : (e.symm x) ^ p = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
        (IsElementaryAbelian.exponent_dvd_p p A) (e.symm x)
    apply_fun e at hxsrc
    simpa [map_pow] using hxsrc

/-- Translating `H0 = 1` between the ambient subgroup and the internal
subgroup of `H`. -/
private theorem theorem_11_7_subgroupOf_H0_eq_bot_iff
    {G : Type u}
    [Group G]
    (H H0 : Subgroup G)
    (hH0H : H0 ≤ H) :
    H0.subgroupOf H = (⊥ : Subgroup H) ↔ H0 = ⊥ := by
  constructor
  · intro hsub
    ext x
    constructor
    · intro hx
      have hxsub : (⟨x, hH0H hx⟩ : H) ∈ H0.subgroupOf H := by
        exact hx
      have hxbot : (⟨x, hH0H hx⟩ : H) ∈ (⊥ : Subgroup H) := by
        simpa [hsub] using hxsub
      have hxone : (⟨x, hH0H hx⟩ : H) = 1 :=
        Subgroup.mem_bot.mp hxbot
      exact Subgroup.mem_bot.mpr (by simpa using congrArg Subtype.val hxone)
    · intro hxbot
      exact (bot_le : (⊥ : Subgroup G) ≤ H0) hxbot
  · intro hbot
    ext x
    constructor
    · intro hx
      have hxG : (x : G) ∈ H0 := hx
      have hxGbot : (x : G) ∈ (⊥ : Subgroup G) := by
        simpa [hbot] using hxG
      have hxone : (x : G) = 1 :=
        Subgroup.mem_bot.mp hxGbot
      exact Subgroup.mem_bot.mpr (Subtype.ext hxone)
    · intro hxbot
      exact (bot_le : (⊥ : Subgroup H) ≤ H0.subgroupOf H) hxbot

/-- A nontrivial ambient `H0` remains nontrivial after viewing it as a
subgroup of `H`. -/
private theorem theorem_11_7_H0_subgroupOf_card_ne_one
    {G : Type u}
    [Group G]
    [Finite G]
    (H H0 : Subgroup G)
    (hH0H : H0 ≤ H) :
    H0 ≠ ⊥ → Nat.card (H0.subgroupOf H) ≠ 1 := by
  intro hne hcard1
  have hcardF : Fintype.card (H0.subgroupOf H) = 1 := by
    simpa [Nat.card_eq_fintype_card] using hcard1
  have hsubsingle : Subsingleton (H0.subgroupOf H) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hsubbot : H0.subgroupOf H = (⊥ : Subgroup H) := by
    ext x
    constructor
    · intro hx
      let y : H0.subgroupOf H := ⟨x, hx⟩
      have hy : y = 1 := Subsingleton.elim y 1
      have hxone : x = 1 := by
        simpa [y] using congrArg Subtype.val hy
      exact Subgroup.mem_bot.mpr hxone
    · intro hxbot
      exact (bot_le : (⊥ : Subgroup H) ≤ H0.subgroupOf H) hxbot
  exact hne ((theorem_11_7_subgroupOf_H0_eq_bot_iff H H0 hH0H).mp hsubbot)

/-- The BG Lemma 1.22 step in PF `(11.7)`: if `H0` is nontrivial, then
inside the `p`-group `H` there is a normal subgroup of `H`, contained in
`H0`, whose cardinality has index `p` in `H0`. -/
private theorem theorem_11_7_exists_normal_subgroup_H0_card_factor
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≠ ⊥ →
        ∃ Q : Subgroup H,
          Q.Normal ∧ Q ≤ H0.subgroupOf H ∧
            Nat.card (H0.subgroupOf H) = p * Nat.card Q := by
  intro h11 hH0ne
  have h11Full := h11
  have hHp : IsPGroup p H :=
    (theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11Full).1
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, hH0H, _hH0normM,
      hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases hquot with ⟨hH0normH, _hne, _hElem⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (IsPGroup p H) := ⟨hHp⟩
  have hH0p : IsPGroup p (H0.subgroupOf H) :=
    hHp.to_subgroup (H0.subgroupOf H)
  rcases hH0p.exists_card_eq with ⟨k, hkcard⟩
  have hkpos : 0 < k := by
    by_contra hknot
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hknot
    have hcard1 : Nat.card (H0.subgroupOf H) = 1 := by
      simpa [hk0] using hkcard
    exact theorem_11_7_H0_subgroupOf_card_ne_one H H0 hH0H hH0ne hcard1
  rcases lemma_1_22 (G := H) p (H0.subgroupOf H) hH0normH k hkcard
      (k - 1) (Nat.pred_le _) with
    ⟨Q, hQnorm, hQle, hQcard⟩
  refine ⟨Q, hQnorm, hQle, ?_⟩
  have hpow : p ^ k = p * p ^ (k - 1) := by
    have hk_succ : k = (k - 1) + 1 := by omega
    nth_rewrite 1 [hk_succ]
    rw [pow_succ, Nat.mul_comm]
  calc
    Nat.card (H0.subgroupOf H) = p ^ k := hkcard
    _ = p * p ^ (k - 1) := hpow
    _ = p * Nat.card Q := by rw [hQcard]

/-- If `Q ≤ N` and `|N| = p |Q|`, then the image of `N` in `G/Q` has
cardinality `p`. -/
private theorem theorem_11_7_quotient_image_card_eq_prime_of_card_factor
    {G : Type u}
    [Group G]
    [Finite G]
    (p : ℕ)
    (N Q : Subgroup G)
    [Q.Normal]
    (hQle : Q ≤ N)
    (hcard : Nat.card N = p * Nat.card Q) :
    Nat.card (N.map (QuotientGroup.mk' Q)) = p := by
  have hQsub_card : Nat.card (Q.subgroupOf N) = Nat.card Q := by
    simpa using
      Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (G := G) (H := Q) (K := N) hQle).toEquiv
  have hquot_card : Nat.card (N ⧸ Q.subgroupOf N) = p := by
    have hmul :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup (α := N) (s := Q.subgroupOf N)
    have hmul' : Nat.card (N ⧸ Q.subgroupOf N) * Nat.card Q = p * Nat.card Q := by
      calc
        Nat.card (N ⧸ Q.subgroupOf N) * Nat.card Q
            = Nat.card (N ⧸ Q.subgroupOf N) * Nat.card (Q.subgroupOf N) := by
                rw [hQsub_card]
        _ = Nat.card N := hmul.symm
        _ = p * Nat.card Q := hcard
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul'
  calc
    Nat.card (N.map (QuotientGroup.mk' Q)) =
        Nat.card (N ⧸ Q.subgroupOf N) := natCard_map_mk'_eq N Q
    _ = p := hquot_card

/-- If `Q` is a normal subgroup of index `p` in a normal subgroup `N` of a
finite `p`-group, then `N/Q` is central in `G/Q`. -/
private theorem theorem_11_7_quotient_image_le_center_of_normal_card_factor
    {G : Type u}
    [Group G]
    [Finite G]
    {p : ℕ}
    [Fact p.Prime]
    [Fact (IsPGroup p G)]
    (N Q : Subgroup G)
    [N.Normal]
    (hQnorm : Q.Normal)
    (hQle : Q ≤ N)
    (hcard : Nat.card N = p * Nat.card Q) :
    N.map (QuotientGroup.mk' Q) ≤ Subgroup.center (G ⧸ Q) := by
  classical
  let : Q.Normal := hQnorm
  let qG : G →* G ⧸ Q := QuotientGroup.mk' Q
  let Nbar : Subgroup (G ⧸ Q) := N.map qG
  have hNbar_norm : Nbar.Normal := by
    simpa [Nbar, qG] using (QuotientGroup.map_normal Q N)
  let : Nbar.Normal := hNbar_norm
  let φ : N →* G ⧸ Q := qG.comp N.subtype
  have hkerφ : φ.ker = Q.subgroupOf N := by
    ext x
    simp [φ, qG, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hrangeφ : φ.range = Nbar := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(n : G), n.property, rfl⟩
    · rintro ⟨g, hgN, rfl⟩
      exact ⟨⟨g, hgN⟩, rfl⟩
  have hQsub_card : Nat.card (Q.subgroupOf N) = Nat.card Q := by
    simpa using
      Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (G := G) (H := Q) (K := N) hQle).toEquiv
  have hquot_card : Nat.card (N ⧸ Q.subgroupOf N) = p := by
    have hmul :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup (α := N) (s := Q.subgroupOf N)
    have hmul' : Nat.card (N ⧸ Q.subgroupOf N) * Nat.card Q = p * Nat.card Q := by
      calc
        Nat.card (N ⧸ Q.subgroupOf N) * Nat.card Q
            = Nat.card (N ⧸ Q.subgroupOf N) * Nat.card (Q.subgroupOf N) := by
                rw [hQsub_card]
        _ = Nat.card N := hmul.symm
        _ = p * Nat.card Q := hcard
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul'
  have hNbar_card : Nat.card Nbar = p := by
    calc
      Nat.card Nbar = Nat.card φ.range := by rw [hrangeφ]
      _ = Nat.card (N ⧸ φ.ker) := by
        exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv).symm
      _ = Nat.card (N ⧸ Q.subgroupOf N) := by rw [hkerφ]
      _ = p := hquot_card
  let : Fact (IsPGroup p (G ⧸ Q)) := ⟨(Fact.out : IsPGroup p G).to_quotient Q⟩
  simpa [Nbar, qG] using
    normal_subgroup_card_eq_prime_le_center (G := G ⧸ Q) (p := p) (N := Nbar) hNbar_card

/-- If `Q` has index `p` in a normal subgroup `N` of a finite `p`-group,
then the ambient commutator `[G,N]` lies in `Q`. -/
private theorem theorem_11_7_commutator_le_of_normal_card_factor
    {G : Type u}
    [Group G]
    [Finite G]
    {p : ℕ}
    [Fact p.Prime]
    [Fact (IsPGroup p G)]
    (N Q : Subgroup G)
    [N.Normal]
    (hQnorm : Q.Normal)
    (hQle : Q ≤ N)
    (hcard : Nat.card N = p * Nat.card Q) :
    ⁅(⊤ : Subgroup G), N⁆ ≤ Q := by
  classical
  let : Q.Normal := hQnorm
  let qG : G →* G ⧸ Q := QuotientGroup.mk' Q
  let Nbar : Subgroup (G ⧸ Q) := N.map qG
  have hNbar_center : Nbar ≤ Subgroup.center (G ⧸ Q) := by
    simpa [Nbar, qG] using
      theorem_11_7_quotient_image_le_center_of_normal_card_factor
        (G := G) (p := p) N Q hQnorm hQle hcard
  rw [Subgroup.commutator_le]
  intro x _ y hy
  have hybar : qG y ∈ Nbar := by
    exact ⟨y, hy, rfl⟩
  have hycent : qG y ∈ Subgroup.center (G ⧸ Q) := hNbar_center hybar
  have hqcomm : qG ⁅x, y⁆ = 1 := by
    have hcomm_yx := Subgroup.mem_center_iff.mp hycent (qG x)
    calc
      qG ⁅x, y⁆ = ⁅qG x, qG y⁆ := by
        simp [qG, commutatorElement_def, MonoidHom.map_mul]
      _ = 1 := by
        simp [commutatorElement_def, hcomm_yx, mul_assoc]
  exact (QuotientGroup.eq_one_iff (N := Q) (x := ⁅x, y⁆)).1 hqcomm

/-- The PF `(11.7)` choice of `Q`, strengthened to include the source
commutator condition `[H,H0] ≤ Q`. -/
private theorem theorem_11_7_exists_normal_subgroup_H0_commutator_card_factor
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≠ ⊥ →
        ∃ Q : Subgroup H,
          Q.Normal ∧ ⁅(⊤ : Subgroup H), H0.subgroupOf H⁆ ≤ Q ∧
            Q ≤ H0.subgroupOf H ∧
              Nat.card (H0.subgroupOf H) = p * Nat.card Q := by
  intro h11 hH0ne
  have h11Full := h11
  have hHp : IsPGroup p H :=
    (theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11Full).1
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases hquot with ⟨hH0normH, _hne, _hElem⟩
  rcases theorem_11_7_exists_normal_subgroup_H0_card_factor
      M MF H U C H0 W1 W2 S τ p q h11Full hH0ne with
    ⟨Q, hQnorm, hQle, hQcard⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (IsPGroup p H) := ⟨hHp⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  have hcomm_le_Q :
      ⁅(⊤ : Subgroup H), H0.subgroupOf H⁆ ≤ Q :=
    theorem_11_7_commutator_le_of_normal_card_factor
      (G := H) (p := p) (N := H0.subgroupOf H) (Q := Q) hQnorm hQle hQcard
  exact ⟨Q, hQnorm, hcomm_le_Q, hQle, hQcard⟩

/-- The cardinality of a finite elementary abelian group determines its
dimension as a `ZMod p` vector space. -/
private theorem theorem_11_7_finrank_eq_of_elementaryAbelian_card
    {A : Type*}
    [Group A]
    [Finite A]
    {p q : ℕ}
    [Fact p.Prime]
    [IsElementaryAbelian p A]
    (hcard : Nat.card A = p ^ q) :
    Module.finrank (ZMod p) (Additive A) = q := by
  let Q := Additive A
  let : AddCommGroup Q := Additive.addCommGroup
  let : Module (ZMod p) Q := inferInstance
  let : Finite Q := inferInstance
  let : FiniteDimensional (ZMod p) Q := Module.Finite.of_finite
  have hcardQ : Nat.card A = p ^ Module.finrank (ZMod p) Q := by
    simpa [Q, Nat.card_eq_fintype_card, ZMod.card] using
      (Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q))
  have hpow : p ^ Module.finrank (ZMod p) Q = p ^ q := by
    rw [← hcardQ, hcard]
  have hfinQ : Module.finrank (ZMod p) Q = q :=
    Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hpow
  simpa [Q] using hfinQ

/-- On an odd-dimensional elementary abelian `p`-group with `p` odd, an
alternating bilinear form over `ZMod p` cannot be nondegenerate. -/
private theorem theorem_11_7_not_nondegenerate_alt_form_of_odd_card_exponent
    {A : Type*}
    [Group A]
    [Finite A]
    {p q : ℕ}
    [Fact p.Prime]
    [IsElementaryAbelian p A]
    (hpodd : Odd p)
    (hqodd : Odd q)
    (hcard : Nat.card A = p ^ q)
    (B : LinearMap.BilinForm (ZMod p) (Additive A))
    (hAlt : B.IsAlt) :
    ¬ B.Nondegenerate := by
  intro hNondeg
  let : FiniteDimensional (ZMod p) (Additive A) := Module.Finite.of_finite
  let : Invertible (2 : ZMod p) :=
    invertibleOfCharPNotDvd (K := ZMod p) (p := p) (t := 2) (by
      intro hp_dvd_two
      have hp_le_two := Nat.le_of_dvd (by decide : 0 < 2) hp_dvd_two
      have hp_ge_two := (Fact.out : Nat.Prime p).two_le
      have hp_ne_two : p ≠ 2 := by
        intro hp_two
        have : ¬ Odd 2 := by decide
        exact this (hp_two ▸ hpodd)
      omega)
  have hEven : Even (Module.finrank (ZMod p) (Additive A)) :=
    even_finrank_of_isAlt_nondegenerate_local
      (K := ZMod p) (V := Additive A) B hAlt hNondeg
  have hdim : Module.finrank (ZMod p) (Additive A) = q :=
    theorem_11_7_finrank_eq_of_elementaryAbelian_card
      (A := A) (p := p) (q := q) hcard
  rw [hdim] at hEven
  exact (Nat.not_even_iff_odd.mpr hqodd) hEven

/-- If `H0` is the ambient derived subgroup of `H`, then internally it is the
usual derived subgroup of the group `H`. -/
private theorem theorem_11_7_H0_subgroupOf_eq_derivedSubgroup_of_ambient_eq
    {G : Type u}
    [Group G]
    (H H0 : Subgroup G)
    (hH0H : H0 ≤ H)
    (hH0eq : H0 = ambientDerivedSubgroup H) :
    H0.subgroupOf H = derivedSubgroup H := by
  subst H0
  simpa using (section15_ambientDerived_subgroupOf_eq (G := G) (M := H))

/-- If `H0 = H'`, then every commutator of elements of `H` belongs to `H0`
as an ambient subgroup. -/
private theorem theorem_11_7_commutator_mem_H0_of_ambientDerived_eq
    {G : Type u}
    [Group G]
    (H H0 : Subgroup G)
    (hH0H : H0 ≤ H)
    (hH0eq : H0 = ambientDerivedSubgroup H) :
    ∀ x y : H, ((⁅x, y⁆ : H) : G) ∈ H0 := by
  intro x y
  have hH0sub_eq : H0.subgroupOf H = derivedSubgroup H :=
    theorem_11_7_H0_subgroupOf_eq_derivedSubgroup_of_ambient_eq H H0 hH0H hH0eq
  have hmem : ⁅x, y⁆ ∈ H0.subgroupOf H := by
    rw [hH0sub_eq]
    change _ ∈ Subgroup.derivedSeries H 1
    rw [Subgroup.derivedSeries_one, commutator]
    exact Subgroup.commutator_mem_commutator (by trivial) (by trivial)
  exact Subgroup.mem_subgroupOf.mp hmem

/-- Endpoint contradiction for the PF `(11.7)` bilinear route: after the
source argument forces all commutators of `H` into `Q`, the facts
`H0 = H'`, `Q ≤ H0`, and `|H0| = p |Q|` are incompatible. -/
private theorem theorem_11_7_false_of_commutator_le_Q_card_factor
    {G : Type u}
    [Group G]
    [Finite G]
    (H H0 : Subgroup G)
    {p : ℕ}
    (Q : Subgroup H)
    (hp : Nat.Prime p)
    (hH0H : H0 ≤ H)
    (hH0eq : H0 = ambientDerivedSubgroup H)
    (hcommH_le_Q : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Q)
    (hQle : Q ≤ H0.subgroupOf H)
    (hcard : Nat.card (H0.subgroupOf H) = p * Nat.card Q) :
    False := by
  have hH0sub_eq : H0.subgroupOf H = derivedSubgroup H :=
    theorem_11_7_H0_subgroupOf_eq_derivedSubgroup_of_ambient_eq H H0 hH0H hH0eq
  have hH0leQ : H0.subgroupOf H ≤ Q := by
    rw [hH0sub_eq]
    change Subgroup.derivedSeries H 1 ≤ Q
    rw [Subgroup.derivedSeries_one]
    simpa [commutator] using hcommH_le_Q
  have hH0sub_eq_Q : H0.subgroupOf H = Q := le_antisymm hH0leQ hQle
  have hp1 : p = 1 := by
    have hmul : p * Nat.card Q = 1 * Nat.card Q := by
      simpa [hH0sub_eq_Q] using hcard.symm
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  exact hp.ne_one hp1

/-- A pointwise zero commutator pairing gives the subgroup commutator
containment needed at the end of PF `(11.7)`. -/
private theorem theorem_11_7_commutator_le_Q_of_pairing_zero
    {H : Type u}
    [Group H]
    (Q : Subgroup H) :
    (∀ x y : H, ⁅x, y⁆ ∈ Q) →
      ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Q := by
  intro hzero
  rw [Subgroup.commutator_le]
  intro x _ y _
  exact hzero x y

/-- The quotient form being zero is exactly membership of each commutator in
`Q`. -/
private theorem theorem_11_7_pairing_zero_of_quotient_commutator_eq_one
    {H : Type u}
    [Group H]
    (Q : Subgroup H)
    [Q.Normal] :
    (∀ x y : H, QuotientGroup.mk' Q ⁅x, y⁆ = 1) →
      ∀ x y : H, ⁅x, y⁆ ∈ Q := by
  intro hzero x y
  exact (QuotientGroup.eq_one_iff (N := Q) (x := ⁅x, y⁆)).1 (hzero x y)

/-- If `N/Q` is central in `H/Q`, multiplying the left commutator argument by
an element of `N` does not change the quotient commutator. -/
private theorem theorem_11_7_quotient_commutator_mul_left_of_center
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [Q.Normal]
    (hNcenter : N.map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q))
    {x y z : H}
    (hz : z ∈ N) :
    QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆ := by
  let qH : H →* H ⧸ Q := QuotientGroup.mk' Q
  have hzcent : qH z ∈ Subgroup.center (H ⧸ Q) := hNcenter ⟨z, hz, rfl⟩
  have hzcomm : ⁅qH z, qH y⁆ = 1 := by
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      ((Subgroup.mem_center_iff.mp hzcent (qH y)).symm)
  calc
    qH ⁅x * z, y⁆ = ⁅qH (x * z), qH y⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]
    _ = ⁅qH x * qH z, qH y⁆ := by simp [qH]
    _ = qH x * ⁅qH z, qH y⁆ * (qH x)⁻¹ * ⁅qH x, qH y⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul]
    _ = ⁅qH x, qH y⁆ := by simp [hzcomm]
    _ = qH ⁅x, y⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]

/-- If `N/Q` is central in `H/Q`, multiplying the right commutator argument by
an element of `N` does not change the quotient commutator. -/
private theorem theorem_11_7_quotient_commutator_mul_right_of_center
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [Q.Normal]
    (hNcenter : N.map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q))
    {x y z : H}
    (hz : z ∈ N) :
    QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆ := by
  let qH : H →* H ⧸ Q := QuotientGroup.mk' Q
  have hzcent : qH z ∈ Subgroup.center (H ⧸ Q) := hNcenter ⟨z, hz, rfl⟩
  have hxzcomm : ⁅qH x, qH z⁆ = 1 := by
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hzcent (qH x))
  calc
    qH ⁅x, y * z⁆ = ⁅qH x, qH (y * z)⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]
    _ = ⁅qH x, qH y * qH z⁆ := by simp [qH]
    _ = ⁅qH x, qH y⁆ * qH y * ⁅qH x, qH z⁆ * (qH y)⁻¹ := by
      rw [commutatorElement_mul_right_eq_mul_conj]
    _ = ⁅qH x, qH y⁆ := by simp [hxzcomm]
    _ = qH ⁅x, y⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]

/-- Multiplicativity of the quotient commutator in the left argument, under
the centrality condition used to define the PF `(11.7)` pairing. -/
private theorem theorem_11_7_quotient_commutator_mul_left
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [Q.Normal]
    (hNcenter : N.map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q))
    (hcommN : ∀ x y : H, ⁅x, y⁆ ∈ N)
    (x₁ x₂ y : H) :
    QuotientGroup.mk' Q ⁅x₁ * x₂, y⁆ =
      QuotientGroup.mk' Q ⁅x₁, y⁆ * QuotientGroup.mk' Q ⁅x₂, y⁆ := by
  let qH : H →* H ⧸ Q := QuotientGroup.mk' Q
  have hc2cent : qH ⁅x₂, y⁆ ∈ Subgroup.center (H ⧸ Q) :=
    hNcenter ⟨⁅x₂, y⁆, hcommN x₂ y, rfl⟩
  have hc2_conj : qH x₁ * qH ⁅x₂, y⁆ * (qH x₁)⁻¹ = qH ⁅x₂, y⁆ :=
    theorem_11_7_conj_eq_self_of_mem_center hc2cent
  have hc2c1 : qH ⁅x₂, y⁆ * qH ⁅x₁, y⁆ = qH ⁅x₁, y⁆ * qH ⁅x₂, y⁆ := by
    exact (Subgroup.mem_center_iff.mp hc2cent (qH ⁅x₁, y⁆)).symm
  calc
    qH ⁅x₁ * x₂, y⁆ = ⁅qH (x₁ * x₂), qH y⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]
    _ = ⁅qH x₁ * qH x₂, qH y⁆ := by simp [qH]
    _ = qH x₁ * ⁅qH x₂, qH y⁆ * (qH x₁)⁻¹ * ⁅qH x₁, qH y⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul]
    _ = qH x₁ * qH ⁅x₂, y⁆ * (qH x₁)⁻¹ * qH ⁅x₁, y⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]
    _ = qH ⁅x₂, y⁆ * qH ⁅x₁, y⁆ := by rw [hc2_conj]
    _ = qH ⁅x₁, y⁆ * qH ⁅x₂, y⁆ := hc2c1

/-- Multiplicativity of the quotient commutator in the right argument, under
the centrality condition used to define the PF `(11.7)` pairing. -/
private theorem theorem_11_7_quotient_commutator_mul_right
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [Q.Normal]
    (hNcenter : N.map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q))
    (hcommN : ∀ x y : H, ⁅x, y⁆ ∈ N)
    (x y₁ y₂ : H) :
    QuotientGroup.mk' Q ⁅x, y₁ * y₂⁆ =
      QuotientGroup.mk' Q ⁅x, y₁⁆ * QuotientGroup.mk' Q ⁅x, y₂⁆ := by
  let qH : H →* H ⧸ Q := QuotientGroup.mk' Q
  have hc2cent : qH ⁅x, y₂⁆ ∈ Subgroup.center (H ⧸ Q) :=
    hNcenter ⟨⁅x, y₂⁆, hcommN x y₂, rfl⟩
  have hc2_conj : qH y₁ * qH ⁅x, y₂⁆ * (qH y₁)⁻¹ = qH ⁅x, y₂⁆ :=
    theorem_11_7_conj_eq_self_of_mem_center hc2cent
  calc
    qH ⁅x, y₁ * y₂⁆ = ⁅qH x, qH (y₁ * y₂)⁆ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]
    _ = ⁅qH x, qH y₁ * qH y₂⁆ := by simp [qH]
    _ = ⁅qH x, qH y₁⁆ * qH y₁ * ⁅qH x, qH y₂⁆ * (qH y₁)⁻¹ := by
      rw [commutatorElement_mul_right_eq_mul_conj]
    _ = qH ⁅x, y₁⁆ * qH y₁ * qH ⁅x, y₂⁆ * (qH y₁)⁻¹ := by
      simp [qH, commutatorElement_def, MonoidHom.map_mul]
    _ = qH ⁅x, y₁⁆ * (qH y₁ * qH ⁅x, y₂⁆ * (qH y₁)⁻¹) := by group
    _ = qH ⁅x, y₁⁆ * qH ⁅x, y₂⁆ := by rw [hc2_conj]

/-- The quotient commutator is alternating on the diagonal. -/
private theorem theorem_11_7_quotient_commutator_self
    {H : Type u}
    [Group H]
    (Q : Subgroup H)
    [Q.Normal]
    (x : H) :
    QuotientGroup.mk' Q ⁅x, x⁆ = 1 := by
  rw [commutatorElement_self]
  simp

/-- Swapping the commutator arguments inverts the quotient commutator. -/
private theorem theorem_11_7_quotient_commutator_swap
    {H : Type u}
    [Group H]
    (Q : Subgroup H)
    [Q.Normal]
    (x y : H) :
    QuotientGroup.mk' Q ⁅y, x⁆ = (QuotientGroup.mk' Q ⁅x, y⁆)⁻¹ := by
  rw [← commutatorElement_inv x y, map_inv]

/-- The commutator pairing induced on `H/N`, with values in `H/Q`, once the
quotient commutator is invariant under changing either argument by `N`. -/
private noncomputable def theorem_11_7_quotientCommutatorPairing
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (hleft : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hright : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆) :
    H ⧸ N → H ⧸ N → H ⧸ Q :=
  fun a b =>
    Quotient.liftOn₂ a b
      (fun x y => QuotientGroup.mk' Q ⁅x, y⁆)
      (by
        intro x₁ y₁ x₂ y₂ hx hy
        have hxq :
            (QuotientGroup.mk' N x₁ : H ⧸ N) = QuotientGroup.mk' N x₂ :=
          Quotient.sound hx
        have hyq :
            (QuotientGroup.mk' N y₁ : H ⧸ N) = QuotientGroup.mk' N y₂ :=
          Quotient.sound hy
        have hxmem : x₁⁻¹ * x₂ ∈ N := QuotientGroup.eq.mp hxq
        have hymem : y₁⁻¹ * y₂ ∈ N := QuotientGroup.eq.mp hyq
        calc
          QuotientGroup.mk' Q ⁅x₁, y₁⁆ =
              QuotientGroup.mk' Q ⁅x₁ * (x₁⁻¹ * x₂), y₁⁆ := by
            symm
            exact hleft x₁ y₁ (x₁⁻¹ * x₂) hxmem
          _ = QuotientGroup.mk' Q ⁅x₂, y₁⁆ := by simp
          _ = QuotientGroup.mk' Q ⁅x₂, y₁ * (y₁⁻¹ * y₂)⁆ := by
            symm
            exact hright x₂ y₁ (y₁⁻¹ * y₂) hymem
          _ = QuotientGroup.mk' Q ⁅x₂, y₂⁆ := by simp)

/-- Evaluation of the induced quotient-commutator pairing on quotient
representatives. -/
private theorem theorem_11_7_quotientCommutatorPairing_mk
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (hleft : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hright : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (x y : H) :
    theorem_11_7_quotientCommutatorPairing N Q hleft hright
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) =
      QuotientGroup.mk' Q ⁅x, y⁆ := by
  rfl

/-- Multiplicativity of the induced quotient-commutator pairing in the left
argument. -/
private theorem theorem_11_7_quotientCommutatorPairing_mul_left
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (hleft : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hright : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hmul_left : ∀ x₁ x₂ y : H,
      QuotientGroup.mk' Q ⁅x₁ * x₂, y⁆ =
        QuotientGroup.mk' Q ⁅x₁, y⁆ * QuotientGroup.mk' Q ⁅x₂, y⁆)
    (a b c : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairing N Q hleft hright (a * b) c =
      theorem_11_7_quotientCommutatorPairing N Q hleft hright a c *
        theorem_11_7_quotientCommutatorPairing N Q hleft hright b c := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N c
  change theorem_11_7_quotientCommutatorPairing N Q hleft hright
      (QuotientGroup.mk' N (x * y)) (QuotientGroup.mk' N z) =
    theorem_11_7_quotientCommutatorPairing N Q hleft hright
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N z) *
      theorem_11_7_quotientCommutatorPairing N Q hleft hright
        (QuotientGroup.mk' N y) (QuotientGroup.mk' N z)
  exact hmul_left x y z

/-- Multiplicativity of the induced quotient-commutator pairing in the right
argument. -/
private theorem theorem_11_7_quotientCommutatorPairing_mul_right
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (hleft : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hright : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hmul_right : ∀ x y₁ y₂ : H,
      QuotientGroup.mk' Q ⁅x, y₁ * y₂⁆ =
        QuotientGroup.mk' Q ⁅x, y₁⁆ * QuotientGroup.mk' Q ⁅x, y₂⁆)
    (a b c : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairing N Q hleft hright a (b * c) =
      theorem_11_7_quotientCommutatorPairing N Q hleft hright a b *
        theorem_11_7_quotientCommutatorPairing N Q hleft hright a c := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N c
  change theorem_11_7_quotientCommutatorPairing N Q hleft hright
      (QuotientGroup.mk' N x) (QuotientGroup.mk' N (y * z)) =
    theorem_11_7_quotientCommutatorPairing N Q hleft hright
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) *
      theorem_11_7_quotientCommutatorPairing N Q hleft hright
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N z)
  exact hmul_right x y z

/-- The induced quotient-commutator pairing vanishes on the diagonal. -/
private theorem theorem_11_7_quotientCommutatorPairing_self
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (hleft : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hright : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hself : ∀ x : H, QuotientGroup.mk' Q ⁅x, x⁆ = 1)
    (a : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairing N Q hleft hright a a = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  exact hself x

/-- Swapping arguments in the induced quotient-commutator pairing inverts the
value. -/
private theorem theorem_11_7_quotientCommutatorPairing_swap
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (hleft : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hright : ∀ x y z : H, z ∈ N →
      QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆)
    (hswap : ∀ x y : H,
      QuotientGroup.mk' Q ⁅y, x⁆ = (QuotientGroup.mk' Q ⁅x, y⁆)⁻¹)
    (a b : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairing N Q hleft hright b a =
      (theorem_11_7_quotientCommutatorPairing N Q hleft hright a b)⁻¹ := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
  exact hswap x y

/-- If the induced quotient pairing is everywhere trivial, then every original
commutator is trivial in the quotient by `Q`. -/
private theorem theorem_11_7_quotient_commutator_eq_one_of_pairing_trivial
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmk : ∀ x y : H,
      pairing (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) =
        QuotientGroup.mk' Q ⁅x, y⁆)
    (htrivial : ∀ a b : H ⧸ N, pairing a b = 1) :
    ∀ x y : H, QuotientGroup.mk' Q ⁅x, y⁆ = 1 := by
  intro x y
  rw [← hmk x y]
  exact htrivial (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)

/-- The induced quotient-commutator pairing takes values in the image of the
commutator-containing subgroup. -/
private theorem theorem_11_7_quotientCommutatorPairing_mem_map
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmk : ∀ x y : H,
      pairing (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) =
        QuotientGroup.mk' Q ⁅x, y⁆)
    (hcommN : ∀ x y : H, ⁅x, y⁆ ∈ N) :
    ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q) := by
  intro a b
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
  rw [hmk x y]
  exact ⟨⁅x, y⁆, hcommN x y, rfl⟩

/-- View a quotient-commutator pairing whose values lie in an image subgroup as
a pairing with that image subgroup as codomain. -/
private def theorem_11_7_quotientCommutatorPairingToImage
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmem : ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q)) :
    H ⧸ N → H ⧸ N → N.map (QuotientGroup.mk' Q) :=
  fun a b => ⟨pairing a b, hmem a b⟩

/-- Coercion back to `H/Q` evaluates the image-valued pairing as the original
quotient pairing. -/
private theorem theorem_11_7_quotientCommutatorPairingToImage_coe
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmem : ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q))
    (a b : H ⧸ N) :
    (theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a b :
        H ⧸ Q) =
      pairing a b := rfl

/-- Multiplicativity in the left variable for the image-valued induced pairing. -/
private theorem theorem_11_7_quotientCommutatorPairingToImage_mul_left
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmem : ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q))
    (hmul_left : ∀ a b c : H ⧸ N, pairing (a * b) c = pairing a c * pairing b c)
    (a b c : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem (a * b) c =
      theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a c *
        theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem b c := by
  ext
  exact hmul_left a b c

/-- Multiplicativity in the right variable for the image-valued induced pairing. -/
private theorem theorem_11_7_quotientCommutatorPairingToImage_mul_right
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmem : ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q))
    (hmul_right : ∀ a b c : H ⧸ N, pairing a (b * c) = pairing a b * pairing a c)
    (a b c : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a (b * c) =
      theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a b *
        theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a c := by
  ext
  exact hmul_right a b c

/-- Diagonal vanishing for the image-valued induced pairing. -/
private theorem theorem_11_7_quotientCommutatorPairingToImage_self
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmem : ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q))
    (hself : ∀ a : H ⧸ N, pairing a a = 1)
    (a : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a a = 1 := by
  ext
  exact hself a

/-- Swap-inverse symmetry for the image-valued induced pairing. -/
private theorem theorem_11_7_quotientCommutatorPairingToImage_swap
    {H : Type u}
    [Group H]
    (N Q : Subgroup H)
    [N.Normal]
    [Q.Normal]
    (pairing : H ⧸ N → H ⧸ N → H ⧸ Q)
    (hmem : ∀ a b : H ⧸ N, pairing a b ∈ N.map (QuotientGroup.mk' Q))
    (hswap : ∀ a b : H ⧸ N, pairing b a = (pairing a b)⁻¹)
    (a b : H ⧸ N) :
    theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem b a =
      (theorem_11_7_quotientCommutatorPairingToImage N Q pairing hmem a b)⁻¹ := by
  ext
  exact hswap a b

/-- A multiplicative pairing between elementary abelian `p`-groups is a
`ZMod p`-bilinear map after passing to additive notation. -/
private def theorem_11_7_additiveBilinMap_of_multiplicativePairing
    {p : ℕ}
    [Fact p.Prime]
    {A B : Type u}
    [Group A]
    [Group B]
    [IsElementaryAbelian p A]
    [IsElementaryAbelian p B]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (hmul_right : ∀ a b c : A, pairing a (b * c) = pairing a b * pairing a c) :
    LinearMap.BilinMap (ZMod p) (Additive A) (Additive B) := by
  have hone_left : ∀ y : A, pairing 1 y = 1 := by
    intro y
    have h := hmul_left 1 1 y
    simpa using (congrArg (fun z => (pairing 1 y)⁻¹ * z) h).symm
  have hone_right : ∀ x : A, pairing x 1 = 1 := by
    intro x
    have h := hmul_right x 1 1
    simpa using (congrArg (fun z => (pairing x 1)⁻¹ * z) h).symm
  let pairingAdd : Additive A →+ AddMonoidHom (Additive A) (Additive B) :=
    { toFun := fun x =>
        { toFun := fun y => Additive.ofMul (pairing (Additive.toMul x) (Additive.toMul y))
          map_zero' := by
            change Additive.ofMul (pairing (Additive.toMul x) 1) = 0
            simp [hone_right]
          map_add' := by
            intro y₁ y₂
            simpa using congrArg Additive.ofMul
              (hmul_right (Additive.toMul x) (Additive.toMul y₁) (Additive.toMul y₂)) }
      map_zero' := by
        apply AddMonoidHom.ext
        intro y
        change Additive.ofMul (pairing 1 (Additive.toMul y)) = 0
        simp [hone_left]
      map_add' := by
        intro x₁ x₂
        apply AddMonoidHom.ext
        intro y
        simpa using congrArg Additive.ofMul
          (hmul_left (Additive.toMul x₁) (Additive.toMul x₂) (Additive.toMul y)) }
  exact
    { toFun := fun x => (pairingAdd x).toZModLinearMap p
      map_add' := by
        intro x₁ x₂
        ext y
        simp
      map_smul' := by
        intro c x
        ext y
        exact DFunLike.congr_fun (ZMod.map_smul pairingAdd c x) y }

/-- The additive bilinear map attached to a multiplicative pairing evaluates to
the same value in additive notation. -/
private theorem theorem_11_7_additiveBilinMap_of_multiplicativePairing_apply
    {p : ℕ}
    [Fact p.Prime]
    {A B : Type u}
    [Group A]
    [Group B]
    [IsElementaryAbelian p A]
    [IsElementaryAbelian p B]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (hmul_right : ∀ a b c : A, pairing a (b * c) = pairing a b * pairing a c)
    (a b : A) :
    theorem_11_7_additiveBilinMap_of_multiplicativePairing
        (p := p) pairing hmul_left hmul_right (Additive.ofMul a) (Additive.ofMul b) =
      Additive.ofMul (pairing a b) := rfl

/-- The left radical of a multiplicative pairing. -/
private def theorem_11_7_pairingLeftRadical
    {A B : Type u}
    [Group A]
    [Group B]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c) :
    Subgroup A where
  carrier := {a | ∀ b : A, pairing a b = 1}
  one_mem' := by
    intro b
    have h := hmul_left 1 1 b
    simpa using (congrArg (fun z => (pairing 1 b)⁻¹ * z) h).symm
  mul_mem' := by
    intro a c ha hc b
    have h := hmul_left a c b
    simpa [ha b, hc b] using h
  inv_mem' := by
    intro a ha b
    have hone : pairing 1 b = 1 := by
      have h := hmul_left 1 1 b
      simpa using (congrArg (fun z => (pairing 1 b)⁻¹ * z) h).symm
    have h := hmul_left a⁻¹ a b
    simpa [ha b, hone] using h.symm

/-- Membership in the left radical is pointwise triviality in the left
argument. -/
private theorem theorem_11_7_pairingLeftRadical_mem
    {A B : Type u}
    [Group A]
    [Group B]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (a : A) :
    a ∈ theorem_11_7_pairingLeftRadical pairing hmul_left ↔
      ∀ b : A, pairing a b = 1 := Iff.rfl

/-- The left radical is all of the source group iff the pairing is pointwise
trivial. -/
private theorem theorem_11_7_pairingLeftRadical_eq_top_iff
    {A B : Type u}
    [Group A]
    [Group B]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c) :
    theorem_11_7_pairingLeftRadical pairing hmul_left = ⊤ ↔
      ∀ a b : A, pairing a b = 1 := by
  constructor
  · intro htop a b
    have ha : a ∈ theorem_11_7_pairingLeftRadical pairing hmul_left := by
      rw [htop]
      trivial
    exact (theorem_11_7_pairingLeftRadical_mem pairing hmul_left a).mp ha b
  · intro htrivial
    ext a
    constructor
    · intro _ha
      trivial
    · intro _ha
      exact (theorem_11_7_pairingLeftRadical_mem pairing hmul_left a).mpr
        (htrivial a)


/-- A pairing invariant under a group action has an invariant left radical. -/
private theorem theorem_11_7_pairingLeftRadical_isInvariant
    {A B Γ : Type u}
    [Group A]
    [Group B]
    [Group Γ]
    [MulDistribMulAction Γ A]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (hinv : ∀ γ : Γ, ∀ a b : A, pairing (γ • a) (γ • b) = pairing a b) :
    IsInvariant Γ A (theorem_11_7_pairingLeftRadical pairing hmul_left) := by
  refine ⟨?_⟩
  intro γ a
  constructor
  · intro ha
    rw [theorem_11_7_pairingLeftRadical_mem pairing hmul_left] at ha ⊢
    intro b
    have hb : γ • (γ⁻¹ • b) = b := by simp [smul_smul]
    calc
      pairing (γ • a) b = pairing (γ • a) (γ • (γ⁻¹ • b)) := by rw [hb]
      _ = pairing a (γ⁻¹ • b) := hinv γ a (γ⁻¹ • b)
      _ = 1 := ha _
  · intro hγa
    rw [theorem_11_7_pairingLeftRadical_mem pairing hmul_left] at hγa ⊢
    intro b
    have hval : pairing (γ • a) (γ • b) = 1 := hγa (γ • b)
    rw [hinv γ a b] at hval
    exact hval

/-- A vector-valued bilinear map can be scalarized by a linear equivalence from
the codomain to the scalar field. -/
private def theorem_11_7_scalarBilinForm_of_linearEquiv
    {K V W : Type*}
    [CommSemiring K]
    [AddCommMonoid V]
    [Module K V]
    [AddCommMonoid W]
    [Module K W]
    (B : LinearMap.BilinMap K V W)
    (e : W ≃ₗ[K] K) :
    LinearMap.BilinForm K V where
  toFun := fun x => e.toLinearMap.comp (B x)
  map_add' := by
    intro x y
    ext z
    simp
  map_smul' := by
    intro c x
    ext z
    simp

/-- Evaluation of the scalarized bilinear form. -/
private theorem theorem_11_7_scalarBilinForm_of_linearEquiv_apply
    {K V W : Type*}
    [CommSemiring K]
    [AddCommMonoid V]
    [Module K V]
    [AddCommMonoid W]
    [Module K W]
    (B : LinearMap.BilinMap K V W)
    (e : W ≃ₗ[K] K)
    (x y : V) :
    theorem_11_7_scalarBilinForm_of_linearEquiv B e x y = e (B x y) := rfl

/-- If the multiplicative left radical is trivial, then the scalarized
bilinear form is nondegenerate. This keeps the radical-to-linear-algebra
transport out of the large PF `(11.7)` source context. -/
private theorem theorem_11_7_scalarBilinForm_nondegenerate_of_pairingLeftRadical_eq_bot
    {p : ℕ}
    [Fact p.Prime]
    {A B : Type u}
    [Group A]
    [Finite A]
    [Group B]
    [IsElementaryAbelian p A]
    [IsElementaryAbelian p B]
    (pairing : A → A → B)
    (hmul_left : ∀ a b c : A, pairing (a * b) c = pairing a c * pairing b c)
    (hmul_right : ∀ a b c : A, pairing a (b * c) = pairing a b * pairing a c)
    (e : Additive B ≃ₗ[ZMod p] ZMod p)
    (hbot : theorem_11_7_pairingLeftRadical pairing hmul_left = ⊥) :
    (theorem_11_7_scalarBilinForm_of_linearEquiv
      (theorem_11_7_additiveBilinMap_of_multiplicativePairing
        (p := p) pairing hmul_left hmul_right)
      e).Nondegenerate := by
  classical
  let : Module.Finite (ZMod p) (Additive A) := Module.Finite.of_finite
  let bilin : LinearMap.BilinMap (ZMod p) (Additive A) (Additive B) :=
    theorem_11_7_additiveBilinMap_of_multiplicativePairing
      (p := p) pairing hmul_left hmul_right
  let form : LinearMap.BilinForm (ZMod p) (Additive A) :=
    theorem_11_7_scalarBilinForm_of_linearEquiv bilin e
  have hker : LinearMap.ker form = ⊥ := by
    ext x
    constructor
    · intro hx
      have hxrad : Additive.toMul x ∈
          theorem_11_7_pairingLeftRadical pairing hmul_left := by
        rw [theorem_11_7_pairingLeftRadical_mem pairing hmul_left]
        intro y
        have hxlin : form x = 0 := LinearMap.mem_ker.mp hx
        have hxzero : form x (Additive.ofMul y) = 0 := by
          simpa using
            congrArg (fun f : Additive A →ₗ[ZMod p] ZMod p => f (Additive.ofMul y))
              hxlin
        have hbilin_zero : bilin x (Additive.ofMul y) = 0 := by
          apply e.injective
          simpa [form, theorem_11_7_scalarBilinForm_of_linearEquiv_apply] using hxzero
        have htemp := hbilin_zero
        rw [← ofMul_toMul x] at htemp
        rw [theorem_11_7_additiveBilinMap_of_multiplicativePairing_apply
          (p := p) pairing hmul_left hmul_right (Additive.toMul x) y] at htemp
        have hzero_eq : (0 : Additive B) = Additive.ofMul (1 : B) := by simp
        rw [hzero_eq] at htemp
        exact (Equiv.injective Additive.ofMul) htemp
      have hxbot : Additive.toMul x ∈ (⊥ : Subgroup A) := by
        simpa [hbot] using hxrad
      have hmul : Additive.toMul x = 1 := by
        simpa using hxbot
      exact Additive.toMul.injective (by simpa using hmul)
    · intro hxbot
      have hx0 : x = 0 := by
        simpa using hxbot
      subst x
      simp
  change form.Nondegenerate
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
  exact hker

set_option maxHeartbeats 800000

/-- The source-hard bilinear-form step in PF `(11.7)`: after choosing `Q`,
the alternating commutator pairing and the irreducible/reducible `U`-action
split force the induced pairing to be zero. -/
private theorem theorem_11_7_quotient_commutator_eq_one_of_bilinear_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (Q : Subgroup H)
    [Q.Normal] :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≠ ⊥ →
        IsPGroup p H →
          H0 = ambientDerivedSubgroup H →
            U ≤ subgroupCentralizerIn U H0 →
              (H0.subgroupOf H).map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q) →
                ⁅(⊤ : Subgroup H), H0.subgroupOf H⁆ ≤ Q →
                  Q ≤ H0.subgroupOf H →
                    Nat.card (H0.subgroupOf H) = p * Nat.card Q →
                      ∀ x y : H, QuotientGroup.mk' Q ⁅x, y⁆ = 1 := by
  intro h11 hH0ne hHp hH0eq hUcent hQcenter hQcomm hQle hQcard
  classical
  have h11Full := h11
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨hp, _hqprime, hpodd, hqodd, _hpq⟩
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases hquot with ⟨hH0normH, _hne, hElem⟩
  let : Fact p.Prime := ⟨hp⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  let : IsElementaryAbelian p (H ⧸ H0.subgroupOf H) := hElem
  have hUnormH : U ≤ Subgroup.normalizer (H : Set G) :=
    theorem_11_6_U_le_normalizer_H_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  let : Subgroup.Normalizes U H := ⟨hUnormH⟩
  have hH0inv : IsInvariant U H (H0.subgroupOf H) := by
    have hforward :
        ∀ (u : U) (x : H), x ∈ H0.subgroupOf H → u • x ∈ H0.subgroupOf H := by
      intro u x hx
      have hxH0 : (x : G) ∈ H0 := Subgroup.mem_subgroupOf.mp hx
      have huCent : (u : G) ∈ Subgroup.centralizer (H0 : Set G) :=
        (hUcent u.property).2
      have hcommute : (u : G) * (x : G) = (x : G) * (u : G) :=
        (Subgroup.mem_centralizer_iff.mp huCent (x : G) hxH0).symm
      have hsmulG :
          ((u • x : H) : G) = (u : G) * (x : G) * (u : G)⁻¹ := by
        simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]
      have hsmul_eq : ((u • x : H) : G) = (x : G) := by
        rw [hsmulG]
        calc
          (u : G) * (x : G) * (u : G)⁻¹ =
              (x : G) * (u : G) * (u : G)⁻¹ := by rw [hcommute]
          _ = (x : G) := by simp [mul_assoc]
      exact Subgroup.mem_subgroupOf.mpr (by simpa [hsmul_eq] using hxH0)
    refine ⟨?_⟩
    intro u x
    constructor
    · exact hforward u x
    · intro hx
      have hx' : u⁻¹ • (u • x) ∈ H0.subgroupOf H :=
        hforward u⁻¹ (u • x) hx
      simpa [smul_smul] using hx'
  let : IsInvariant U H (H0.subgroupOf H) := hH0inv
  have hQinv : IsInvariant U H Q := by
    have hforward :
        ∀ (u : U) (x : H), x ∈ Q → u • x ∈ Q := by
      intro u x hx
      have hxH0 : (x : G) ∈ H0 := Subgroup.mem_subgroupOf.mp (hQle hx)
      have huCent : (u : G) ∈ Subgroup.centralizer (H0 : Set G) :=
        (hUcent u.property).2
      have hcommute : (u : G) * (x : G) = (x : G) * (u : G) :=
        (Subgroup.mem_centralizer_iff.mp huCent (x : G) hxH0).symm
      have hsmulG :
          ((u • x : H) : G) = (u : G) * (x : G) * (u : G)⁻¹ := by
        simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]
      have hsmul_eq : ((u • x : H) : G) = (x : G) := by
        rw [hsmulG]
        calc
          (u : G) * (x : G) * (u : G)⁻¹ =
              (x : G) * (u : G) * (u : G)⁻¹ := by rw [hcommute]
          _ = (x : G) := by simp [mul_assoc]
      have hsmul_eq_H : u • x = x := Subtype.ext hsmul_eq
      simpa [hsmul_eq_H] using hx
    refine ⟨?_⟩
    intro u x
    constructor
    · exact hforward u x
    · intro hx
      have hx' : u⁻¹ • (u • x) ∈ Q :=
        hforward u⁻¹ (u • x) hx
      simpa [smul_smul] using hx'
  let : IsInvariant U H Q := hQinv
  let Hbar := H ⧸ H0.subgroupOf H
  let : MulAction.QuotientAction U (H0.subgroupOf H) :=
    quotientAction_of_isInvariant (A := U) (G := H) (H0.subgroupOf H) hH0inv
  let : MulDistribMulAction U Hbar :=
    quotientMulDistribMulAction (A := U) (G := H) (H0.subgroupOf H) hH0inv
  let : MulAction.QuotientAction U Q :=
    quotientAction_of_isInvariant (A := U) (G := H) Q hQinv
  let : MulDistribMulAction U (H ⧸ Q) :=
    quotientMulDistribMulAction (A := U) (G := H) Q hQinv
  let : FiniteDimensional (ZMod p) (Additive Hbar) := Module.Finite.of_finite
  have hHbar_card : Nat.card Hbar = p ^ q :=
    theorem_11_pf96_H_quotient_card_eq_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hH0normH h11Full
  have hHbar_finrank :
      Module.finrank (ZMod p) (Additive Hbar) = q :=
    theorem_11_7_finrank_eq_of_elementaryAbelian_card
      (A := Hbar) (p := p) (q := q) hHbar_card
  have hHbar_finrank_odd :
      Odd (Module.finrank (ZMod p) (Additive Hbar)) := by
    simpa [hHbar_finrank] using hqodd
  have hHbar_alt_obstruction :
      ∀ B : LinearMap.BilinForm (ZMod p) (Additive Hbar),
        B.IsAlt → ¬ B.Nondegenerate := by
    intro B hAlt
    exact theorem_11_7_not_nondegenerate_alt_form_of_odd_card_exponent
      (A := Hbar) (p := p) (q := q) hpodd hqodd hHbar_card B hAlt
  have hcomm_mem_H0 : ∀ x y : H, ((⁅x, y⁆ : H) : G) ∈ H0 :=
    theorem_11_7_commutator_mem_H0_of_ambientDerived_eq H H0 _hH0H hH0eq
  have hcomm_mem_H0_sub : ∀ x y : H, ⁅x, y⁆ ∈ H0.subgroupOf H := by
    intro x y
    exact Subgroup.mem_subgroupOf.mpr (hcomm_mem_H0 x y)
  have hH0_coset_left :
      ∀ x y z : H, z ∈ H0.subgroupOf H →
        QuotientGroup.mk' Q ⁅x * z, y⁆ = QuotientGroup.mk' Q ⁅x, y⁆ := by
    intro x y z hz
    exact theorem_11_7_quotient_commutator_mul_left_of_center
      (H0.subgroupOf H) Q hQcenter hz
  have hH0_coset_right :
      ∀ x y z : H, z ∈ H0.subgroupOf H →
        QuotientGroup.mk' Q ⁅x, y * z⁆ = QuotientGroup.mk' Q ⁅x, y⁆ := by
    intro x y z hz
    exact theorem_11_7_quotient_commutator_mul_right_of_center
      (H0.subgroupOf H) Q hQcenter hz
  have hHbar_mul_left :
      ∀ x₁ x₂ y : H,
        QuotientGroup.mk' Q ⁅x₁ * x₂, y⁆ =
          QuotientGroup.mk' Q ⁅x₁, y⁆ * QuotientGroup.mk' Q ⁅x₂, y⁆ := by
    intro x₁ x₂ y
    exact theorem_11_7_quotient_commutator_mul_left
      (H0.subgroupOf H) Q hQcenter hcomm_mem_H0_sub x₁ x₂ y
  have hHbar_mul_right :
      ∀ x y₁ y₂ : H,
        QuotientGroup.mk' Q ⁅x, y₁ * y₂⁆ =
          QuotientGroup.mk' Q ⁅x, y₁⁆ * QuotientGroup.mk' Q ⁅x, y₂⁆ := by
    intro x y₁ y₂
    exact theorem_11_7_quotient_commutator_mul_right
      (H0.subgroupOf H) Q hQcenter hcomm_mem_H0_sub x y₁ y₂
  have hHbar_self :
      ∀ x : H, QuotientGroup.mk' Q ⁅x, x⁆ = 1 := by
    intro x
    exact theorem_11_7_quotient_commutator_self Q x
  have hHbar_swap :
      ∀ x y : H,
        QuotientGroup.mk' Q ⁅y, x⁆ = (QuotientGroup.mk' Q ⁅x, y⁆)⁻¹ := by
    intro x y
    exact theorem_11_7_quotient_commutator_swap Q x y
  let commPairing : Hbar → Hbar → H ⧸ Q :=
    theorem_11_7_quotientCommutatorPairing (H0.subgroupOf H) Q
      hH0_coset_left hH0_coset_right
  let H0bar : Subgroup (H ⧸ Q) := (H0.subgroupOf H).map (QuotientGroup.mk' Q)
  have hH0bar_card : Nat.card H0bar = p := by
    exact theorem_11_7_quotient_image_card_eq_prime_of_card_factor
      p (H0.subgroupOf H) Q hQle hQcard
  have hH0bar_cyclic : IsCyclic H0bar :=
    isCyclic_of_prime_card hH0bar_card
  let : IsCyclic H0bar := hH0bar_cyclic
  let : IsElementaryAbelian p H0bar :=
    isElementaryAbelian_of_prime_card_isCyclic (p := p) hH0bar_card
  let : FiniteDimensional (ZMod p) (Additive H0bar) := Module.Finite.of_finite
  have hH0bar_finrank :
      Module.finrank (ZMod p) (Additive H0bar) = 1 := by
    exact theorem_11_7_finrank_eq_of_elementaryAbelian_card
      (A := H0bar) (p := p) (q := 1) (by simpa [pow_one] using hH0bar_card)
  have hcommPairing_mk :
      ∀ x y : H,
        commPairing (QuotientGroup.mk' (H0.subgroupOf H) x)
            (QuotientGroup.mk' (H0.subgroupOf H) y) =
          QuotientGroup.mk' Q ⁅x, y⁆ := by
    intro x y
    exact theorem_11_7_quotientCommutatorPairing_mk
      (H0.subgroupOf H) Q hH0_coset_left hH0_coset_right x y
  have hcommPairing_mem_H0bar :
      ∀ a b : Hbar,
        commPairing a b ∈ H0bar := by
    exact theorem_11_7_quotientCommutatorPairing_mem_map
      (H0.subgroupOf H) Q commPairing hcommPairing_mk hcomm_mem_H0_sub
  let commPairingH0bar : Hbar → Hbar → H0bar :=
    theorem_11_7_quotientCommutatorPairingToImage
      (H0.subgroupOf H) Q commPairing hcommPairing_mem_H0bar
  have hcommPairingH0bar_coe :
      ∀ a b : Hbar, (commPairingH0bar a b : H ⧸ Q) = commPairing a b := by
    intro a b
    exact theorem_11_7_quotientCommutatorPairingToImage_coe
      (H0.subgroupOf H) Q commPairing hcommPairing_mem_H0bar a b
  have hcommPairing_mul_left :
      ∀ a b c : Hbar, commPairing (a * b) c =
        commPairing a c * commPairing b c := by
    intro a b c
    exact theorem_11_7_quotientCommutatorPairing_mul_left
      (H0.subgroupOf H) Q hH0_coset_left hH0_coset_right hHbar_mul_left a b c
  have hcommPairing_mul_right :
      ∀ a b c : Hbar, commPairing a (b * c) =
        commPairing a b * commPairing a c := by
    intro a b c
    exact theorem_11_7_quotientCommutatorPairing_mul_right
      (H0.subgroupOf H) Q hH0_coset_left hH0_coset_right hHbar_mul_right a b c
  have hcommPairing_self :
      ∀ a : Hbar, commPairing a a = 1 := by
    intro a
    exact theorem_11_7_quotientCommutatorPairing_self
      (H0.subgroupOf H) Q hH0_coset_left hH0_coset_right hHbar_self a
  have hcommPairing_swap :
      ∀ a b : Hbar, commPairing b a = (commPairing a b)⁻¹ := by
    intro a b
    exact theorem_11_7_quotientCommutatorPairing_swap
      (H0.subgroupOf H) Q hH0_coset_left hH0_coset_right hHbar_swap a b
  have hcommPairingH0bar_mul_left :
      ∀ a b c : Hbar, commPairingH0bar (a * b) c =
        commPairingH0bar a c * commPairingH0bar b c := by
    intro a b c
    exact theorem_11_7_quotientCommutatorPairingToImage_mul_left
      (H0.subgroupOf H) Q commPairing hcommPairing_mem_H0bar
      hcommPairing_mul_left a b c
  have hcommPairingH0bar_mul_right :
      ∀ a b c : Hbar, commPairingH0bar a (b * c) =
        commPairingH0bar a b * commPairingH0bar a c := by
    intro a b c
    exact theorem_11_7_quotientCommutatorPairingToImage_mul_right
      (H0.subgroupOf H) Q commPairing hcommPairing_mem_H0bar
      hcommPairing_mul_right a b c
  have hcommPairingH0bar_self :
      ∀ a : Hbar, commPairingH0bar a a = 1 := by
    intro a
    exact theorem_11_7_quotientCommutatorPairingToImage_self
      (H0.subgroupOf H) Q commPairing hcommPairing_mem_H0bar
      hcommPairing_self a
  have hcommPairingH0bar_swap :
      ∀ a b : Hbar, commPairingH0bar b a = (commPairingH0bar a b)⁻¹ := by
    intro a b
    exact theorem_11_7_quotientCommutatorPairingToImage_swap
      (H0.subgroupOf H) Q commPairing hcommPairing_mem_H0bar
      hcommPairing_swap a b
  let commPairingBilin :
      LinearMap.BilinMap (ZMod p) (Additive Hbar) (Additive H0bar) :=
    theorem_11_7_additiveBilinMap_of_multiplicativePairing
      (p := p) commPairingH0bar hcommPairingH0bar_mul_left hcommPairingH0bar_mul_right
  have hcommPairingBilin_apply :
      ∀ a b : Hbar,
        commPairingBilin (Additive.ofMul a) (Additive.ofMul b) =
          Additive.ofMul (commPairingH0bar a b) := by
    intro a b
    exact theorem_11_7_additiveBilinMap_of_multiplicativePairing_apply
      (p := p) commPairingH0bar hcommPairingH0bar_mul_left
      hcommPairingH0bar_mul_right a b
  have hcommPairingBilin_self :
      ∀ a : Additive Hbar, commPairingBilin a a = 0 := by
    intro a
    rw [← ofMul_toMul a, hcommPairingBilin_apply]
    simp [hcommPairingH0bar_self (Additive.toMul a)]
  let H0barToScalar : Additive H0bar ≃ₗ[ZMod p] ZMod p :=
    (Classical.choice
      (Module.nonempty_linearEquiv_of_finrank_eq_one hH0bar_finrank)).symm
  let commPairingForm : LinearMap.BilinForm (ZMod p) (Additive Hbar) :=
    theorem_11_7_scalarBilinForm_of_linearEquiv commPairingBilin H0barToScalar
  have hcommPairingForm_apply :
      ∀ a b : Additive Hbar,
        commPairingForm a b = H0barToScalar (commPairingBilin a b) := by
    intro a b
    exact theorem_11_7_scalarBilinForm_of_linearEquiv_apply
      commPairingBilin H0barToScalar a b
  have hcommPairingForm_alt : commPairingForm.IsAlt := by
    intro a
    simp [hcommPairingForm_apply, hcommPairingBilin_self a]
  have hHbar_U_invariant :
      ∀ u : U, ∀ x y : H,
        QuotientGroup.mk' Q ⁅u • x, u • y⁆ = QuotientGroup.mk' Q ⁅x, y⁆ := by
    intro u x y
    have hcommH0 : ((⁅x, y⁆ : H) : G) ∈ H0 := hcomm_mem_H0 x y
    have huCent : (u : G) ∈ Subgroup.centralizer (H0 : Set G) :=
      (hUcent u.property).2
    have hcommute :
        (u : G) * ((⁅x, y⁆ : H) : G) = ((⁅x, y⁆ : H) : G) * (u : G) :=
      (Subgroup.mem_centralizer_iff.mp huCent (((⁅x, y⁆ : H) : G)) hcommH0).symm
    have hsmulG :
        ((u • ⁅x, y⁆ : H) : G) =
          (u : G) * ((⁅x, y⁆ : H) : G) * (u : G)⁻¹ := by
      simp [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe]
    have hsmul_eq : u • ⁅x, y⁆ = ⁅x, y⁆ := by
      apply Subtype.ext
      rw [hsmulG]
      calc
        (u : G) * ((⁅x, y⁆ : H) : G) * (u : G)⁻¹ =
            ((⁅x, y⁆ : H) : G) * (u : G) * (u : G)⁻¹ := by rw [hcommute]
        _ = ((⁅x, y⁆ : H) : G) := by simp [mul_assoc]
    calc
      QuotientGroup.mk' Q ⁅u • x, u • y⁆ =
          QuotientGroup.mk' Q (u • ⁅x, y⁆) := by
            rw [← theorem_11_7_smul_commutatorElement u x y]
      _ = QuotientGroup.mk' Q ⁅x, y⁆ := by rw [hsmul_eq]
  have hcommPairing_U_invariant :
      ∀ u : U, ∀ a b : Hbar,
        commPairing (u • a) (u • b) = commPairing a b := by
    intro u a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (H0.subgroupOf H) a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (H0.subgroupOf H) b
    change commPairing ((u • x : H) : Hbar) ((u • y : H) : Hbar) =
      commPairing ((x : H) : Hbar) ((y : H) : Hbar)
    have hleft :
        commPairing ((u • x : H) : Hbar) ((u • y : H) : Hbar) =
          QuotientGroup.mk' Q ⁅u • x, u • y⁆ := by
      simpa using hcommPairing_mk (u • x) (u • y)
    have hright :
        commPairing ((x : H) : Hbar) ((y : H) : Hbar) =
          QuotientGroup.mk' Q ⁅x, y⁆ := by
      simpa using hcommPairing_mk x y
    rw [hleft, hright]
    exact hHbar_U_invariant u x y
  have hcommPairingH0bar_U_invariant :
      ∀ u : U, ∀ a b : Hbar,
        commPairingH0bar (u • a) (u • b) = commPairingH0bar a b := by
    intro u a b
    ext
    rw [hcommPairingH0bar_coe (u • a) (u • b), hcommPairingH0bar_coe a b]
    exact hcommPairing_U_invariant u a b
  let leftRadical : Subgroup Hbar :=
    theorem_11_7_pairingLeftRadical commPairingH0bar hcommPairingH0bar_mul_left
  have hleftRadical_invariant : IsInvariant U Hbar leftRadical := by
    exact theorem_11_7_pairingLeftRadical_isInvariant
      commPairingH0bar hcommPairingH0bar_mul_left hcommPairingH0bar_U_invariant
  have hleftRadical_ne_bot : leftRadical ≠ ⊥ := by
    intro hbot
    have hbot' :
        theorem_11_7_pairingLeftRadical commPairingH0bar
          hcommPairingH0bar_mul_left = ⊥ := by
      dsimp [leftRadical] at hbot
      exact hbot
    have hNondeg : commPairingForm.Nondegenerate := by
      simpa [commPairingForm, commPairingBilin] using
        theorem_11_7_scalarBilinForm_nondegenerate_of_pairingLeftRadical_eq_bot
          (p := p) commPairingH0bar hcommPairingH0bar_mul_left
          hcommPairingH0bar_mul_right H0barToScalar hbot'
    exact (hHbar_alt_obstruction commPairingForm hcommPairingForm_alt) hNondeg
  have hcase97 :
      ∃ C9 : Subgroup G, ∃ u : ℕ,
        (∃ a : ℕ,
          Section9.case_9_7_a_data M MF U W1 W2 H0 C9 p q a ∧
            Section9.case_9_7_a_pairingVanishingData MF U H0 q) ∨
          Section9.case_9_7_b_data M MF U W1 W2 H0 C9 p q u := by
    have hMFdata := _hPDef.1.1
    rcases hMFdata with ⟨hMFleM, hMFnormal, _hMFnil, _hMFhall⟩
    have hUleM : U ≤ M :=
      _hUleD.trans (section15_ambientDerived_le (G := G) (M := M))
    have hMnormMF : M ≤ Subgroup.normalizer (MF : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hMFleM).1
        hMFnormal
    have hUnormMF : U ≤ Subgroup.normalizer (MF : Set G) := hUleM.trans hMnormMF
    let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    have hH0normMF : (H0.subgroupOf MF).Normal := by
      rw [← _hHMF]
      exact hH0normH
    have hH0invU : IsInvariant U MF (H0.subgroupOf MF) :=
      Section9.subgroupOf_MF_isInvariant_of_subgroupOf_M_normal_sec9
        M MF U H0 hMFleM hUleM _hH0normM.2 hUnormMF
    rcases Section9.exists_quotientCentralizerIn_normal_of_invariant_sec9
        hH0normMF hH0invU with ⟨C9, hCent, hCnormal⟩
    let u := Nat.card (U ⧸ C9.subgroupOf U)
    have hBarU : Section9.quotientBarUCardinality U C9 u :=
      ⟨hCent.1, hCnormal, rfl⟩
    refine ⟨C9, u, ?_⟩
    have h92 : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
      theorem_11_hypothesis_9_2_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11Full
    let hp' : Nat.Primes := ⟨p, hp⟩
    have h94 : Section9.hoReductionData M MF U W2 H0 hp' :=
      theorem_11_hoReductionData_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q hp h11Full
    have h92Nat :
        Section9.hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := by
      exact Section9.hypothesis_9_2_with_card_W1_sec9 h92
    have htypeIIIIV : section16TypeIII M MF ∨ section16TypeIV M MF := by
      simpa [_hHMF] using _htype
    rcases Section9.theorem_9_6_typeIIIIV_cardinality_source_core_sec9
        M MF U W1 W2 H0 hp' h92Nat h94 htypeIIIIV with
      ⟨hWbar2, hcard⟩
    have hchief : IsChiefFactor (H0.subgroupOf M) (MF.subgroupOf M) := by
      simpa [_hHMF] using _hchief
    have hp96 :
        ∃ hp'' : Nat.Primes,
          hp''.val = p ∧
            Section9.hoReductionData M MF U W2 H0 hp'' ∧
            Section9.quotientChiefFactorData_9_6 M MF H0 W1 hp'' := by
      refine ⟨hp', rfl, h94, ?_⟩
      exact Section9.quotientChiefFactorData_9_6_of_source_facts
        M MF U W1 W2 H0 hp' h92Nat h94 hchief hWbar2 hcard
    exact theorem_11_case_9_7_split_of_exact_quotient_centralizer
      M MF H U C C9 H0 W1 W2 S τ p q u h11Full h92 hp96 hCent hBarU
  have hleftRadical_top : leftRadical = ⊤ := by
    -- The remaining source-hard work is to show the radical is `⊤`: in the
    -- irreducible case, the alternative `⊥` contradicts the odd-dimensional
    -- alternating-form obstruction; in the reducible case, PF `(9.7.a)` forces
    -- all pairings to vanish.
    subst H
    rcases hcase97 with ⟨C9, u, hcase⟩
    rcases hcase with hcaseA | hcaseB
    · -- Reducible PF `(9.7.a)` branch: the source character/scalar-action
      -- argument must still be formalized to show each component lies in the
      -- left radical; the direct-sum lattice assembly is formalized below.
      rcases hcaseA with ⟨a, hcaseA, hpairingVanishing⟩
      rcases hpairingVanishing with
        ⟨_hnormalPairing, _hUnormMFPairing, _hH0invPairing, components,
          hcomponents_top, hcomponents_vanish⟩
      rcases hcaseA with
        ⟨_h92a, _hH0MFa, _hCa, _hpa, _hqa, _h94a, hdecomp, _hcarda,
          _hadiv, _hcharEmbed⟩
      rcases hdecomp with ⟨_hnormalA, _componentsA, _hcardComp, _hnormComp,
        _hindepComp, _hcomponentsA_top, _hfactorComp, _hwConjComp⟩
      have hcomponents_radical :
          ∀ i : Fin q, components i ≤ leftRadical := by
        intro i x hx
        exact (theorem_11_7_pairingLeftRadical_mem
          commPairingH0bar hcommPairingH0bar_mul_left x).mpr
          (hcomponents_vanish commPairingH0bar hcommPairingH0bar_mul_left
            hcommPairingH0bar_mul_right hcommPairingH0bar_self
            hcommPairingH0bar_U_invariant i x hx)
      apply eq_top_iff.mpr
      rw [← hcomponents_top]
      exact iSup_le hcomponents_radical
    · rcases hcaseB with
        ⟨_h92b, _hH0MFb, _hCb, _hpb, _hqb, _hpdatab, _hcardb,
          _hcentb, _hcycb, hirr, _hfieldb, _hcopb, _hdivb⟩
      rcases hirr with ⟨hnormalMF, hirr⟩
      let : (H0.subgroupOf MF).Normal := hnormalMF
      have hnorm :
          Section9.quotientSubgroupNormalizedBy MF H0 U leftRadical :=
        Section9.quotientSubgroupNormalizedBy_of_isInvariant_sec9
          MF H0 U hH0inv leftRadical hleftRadical_invariant
      rcases hirr leftRadical hnorm with hbot | htop
      · exact False.elim (hleftRadical_ne_bot hbot)
      · exact htop
  have hcommPairingH0bar_trivial :
      ∀ a b : Hbar, commPairingH0bar a b = 1 := by
    exact (theorem_11_7_pairingLeftRadical_eq_top_iff
      commPairingH0bar hcommPairingH0bar_mul_left).mp hleftRadical_top
  have hcommPairing_trivial :
      ∀ a b : Hbar, commPairing a b = 1 := by
    intro a b
    have hval :=
      congrArg (fun z : H0bar => (z : H ⧸ Q)) (hcommPairingH0bar_trivial a b)
    change (commPairingH0bar a b : H ⧸ Q) = 1 at hval
    rw [hcommPairingH0bar_coe a b] at hval
    simpa using hval
  exact theorem_11_7_quotient_commutator_eq_one_of_pairing_trivial
    (H0.subgroupOf H) Q commPairing hcommPairing_mk hcommPairing_trivial

set_option maxHeartbeats 200000

/-- The source-hard bilinear-form step in PF `(11.7)`: after choosing `Q`,
the alternating commutator pairing and the irreducible/reducible `U`-action
split force the induced pairing to be zero. -/
private theorem theorem_11_7_pairing_zero_of_bilinear_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (Q : Subgroup H)
    [Q.Normal] :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≠ ⊥ →
        IsPGroup p H →
          H0 = ambientDerivedSubgroup H →
            U ≤ subgroupCentralizerIn U H0 →
              (H0.subgroupOf H).map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q) →
                ⁅(⊤ : Subgroup H), H0.subgroupOf H⁆ ≤ Q →
                  Q ≤ H0.subgroupOf H →
                    Nat.card (H0.subgroupOf H) = p * Nat.card Q →
                      ∀ x y : H, ⁅x, y⁆ ∈ Q := by
  intro h11 hH0ne hHp hH0eq hUcent hQcenter hQcomm hQle hQcard
  exact theorem_11_7_pairing_zero_of_quotient_commutator_eq_one Q
    (theorem_11_7_quotient_commutator_eq_one_of_bilinear_source
      M MF H U C H0 W1 W2 S τ p q Q h11 hH0ne hHp hH0eq hUcent
      hQcenter hQcomm hQle hQcard)

/-- The source-hard bilinear-form step in PF `(11.7)`: after choosing `Q`,
the alternating commutator pairing and the irreducible/reducible `U`-action
split force all commutators of `H` to lie in `Q`. -/
private theorem theorem_11_7_commutator_le_Q_of_bilinear_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (Q : Subgroup H)
    [Q.Normal] :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≠ ⊥ →
        IsPGroup p H →
          H0 = ambientDerivedSubgroup H →
            U ≤ subgroupCentralizerIn U H0 →
              (H0.subgroupOf H).map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q) →
                ⁅(⊤ : Subgroup H), H0.subgroupOf H⁆ ≤ Q →
                  Q ≤ H0.subgroupOf H →
                    Nat.card (H0.subgroupOf H) = p * Nat.card Q →
                      ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Q := by
  intro h11 hH0ne hHp hH0eq hUcent hQcenter hQcomm hQle hQcard
  exact theorem_11_7_commutator_le_Q_of_pairing_zero Q
    (theorem_11_7_pairing_zero_of_bilinear_source
      M MF H U C H0 W1 W2 S τ p q Q h11 hH0ne hHp hH0eq hUcent
      hQcenter hQcomm hQle hQcard)

/-- The remaining contradiction core of PF `(11.7)` after the source
bilinear-form step has forced `[H,H] ≤ Q`. -/
private theorem theorem_11_7_bilinear_form_contradiction_of_Q
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (Q : Subgroup H)
    [Q.Normal] :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 ≠ ⊥ →
        IsPGroup p H →
          H0 = ambientDerivedSubgroup H →
            U ≤ subgroupCentralizerIn U H0 →
              (H0.subgroupOf H).map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q) →
                ⁅(⊤ : Subgroup H), H0.subgroupOf H⁆ ≤ Q →
                  Q ≤ H0.subgroupOf H →
                    Nat.card (H0.subgroupOf H) = p * Nat.card Q →
                      False := by
  intro h11 hH0ne hHp hH0eq hUcent hQcenter hQcomm hQle hQcard
  have h11Full := h11
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨hp, _hqprime, _hpodd, _hqodd, _hpq⟩
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  have hcommH_le_Q : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Q :=
    theorem_11_7_commutator_le_Q_of_bilinear_source
      M MF H U C H0 W1 W2 S τ p q Q h11Full hH0ne hHp hH0eq hUcent
      hQcenter hQcomm hQle hQcard
  exact theorem_11_7_false_of_commutator_le_Q_card_factor
    H H0 Q hp hH0H hH0eq hcommH_le_Q hQle hQcard

/-- Source bridge for PF `(11.7)`: the hard bilinear-form argument proving
`H0 = 1`. -/
private theorem theorem_11_7_H0_eq_bot_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      H0 = ⊥ := by
  intro h11
  by_contra hH0ne
  have h11Full := h11
  have hHp : IsPGroup p H :=
    (theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11Full).1
  have hH0eq : H0 = ambientDerivedSubgroup H :=
    theorem_11_6_H0_eq_ambientDerived_H_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  have hUcent : U ≤ subgroupCentralizerIn U H0 :=
    theorem_11_6_U_le_centralizer_H0_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases hquot with ⟨hH0normH, _hne, _hElem⟩
  rcases theorem_11_7_exists_normal_subgroup_H0_commutator_card_factor
      M MF H U C H0 W1 W2 S τ p q h11Full hH0ne with
    ⟨Q, hQnorm, hQcomm, hQle, hQcard⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (IsPGroup p H) := ⟨hHp⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  let : Q.Normal := hQnorm
  have hQcenter :
      (H0.subgroupOf H).map (QuotientGroup.mk' Q) ≤ Subgroup.center (H ⧸ Q) :=
    theorem_11_7_quotient_image_le_center_of_normal_card_factor
      (G := H) (p := p) (N := H0.subgroupOf H) (Q := Q) hQnorm hQle hQcard
  exact False.elim
    (theorem_11_7_bilinear_form_contradiction_of_Q
      M MF H U C H0 W1 W2 S τ p q Q h11Full hH0ne hHp hH0eq hUcent hQcenter
      hQcomm hQle hQcard)

/-- PF `(11.7)` once the hard source bridge `H0 = 1` is available. -/
public theorem theorem_11_7
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      IsElementaryAbelian p H ∧
        Nat.card H = p ^ q ∧
        H0 = ⊥ := by
  intro h11
  have h11Full := h11
  have hH0bot : H0 = ⊥ :=
    theorem_11_7_H0_eq_bot_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11Full
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases hquot with ⟨hH0normH, _hne, hElem⟩
  let : (H0.subgroupOf H).Normal := hH0normH
  have hH0sub_bot : H0.subgroupOf H = (⊥ : Subgroup H) := by
    rw [hH0bot, Subgroup.bot_subgroupOf]
  let e : H ⧸ H0.subgroupOf H ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hH0sub_bot).trans
      (QuotientGroup.quotientBot (G := H))
  have hElemH : IsElementaryAbelian p H :=
    theorem_11_7_isElementaryAbelian_of_equiv (p := p) e hElem
  have hQcard : Nat.card (H ⧸ H0.subgroupOf H) = p ^ q :=
    theorem_11_pf96_H_quotient_card_eq_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hH0normH h11Full
  have hHcard : Nat.card H = p ^ q := by
    have hcard : Nat.card (H ⧸ H0.subgroupOf H) = Nat.card H :=
      Nat.card_congr e.toEquiv
    rw [hcard] at hQcard
    exact hQcard
  exact ⟨hElemH, hHcard, hH0bot⟩

/-- After `(11.7)`, the Section 11 definition `C = C_U(H)` is the exact PF
`(9.5)` quotient centralizer `C_U(MF/H0)`: Hypothesis `(11.2)` rewrites
`H = MF`, and `(11.7)` gives `H0 = 1`. -/
private theorem theorem_11_quotientCentralizerIn_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.quotientCentralizerIn MF H0 U C := by
  intro h11
  have h11Full := h11
  rcases h11 with
    ⟨_h10, hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11Full).2.2
  refine ⟨?_, ?_⟩
  · rw [hCeq]
    exact inf_le_left
  · intro x hxU
    constructor
    · intro hxC h hhMF
      exact theorem_11_quotientCentralizedBy_C_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11Full x hxC h hhMF
    · intro hcentral
      rw [hCeq]
      refine ⟨hxU, ?_⟩
      exact Subgroup.mem_centralizer_iff.mpr (by
        intro h hhH
        have hhMF : h ∈ MF := by
          simpa [hHMF] using hhH
        have hcommMem : ⁅x, h⁆ ∈ H0 := hcentral h hhMF
        have hcommBot : ⁅x, h⁆ ∈ (⊥ : Subgroup G) := by
          simpa [hH0bot] using hcommMem
        have hcommOne : ⁅x, h⁆ = 1 := Subgroup.mem_bot.mp hcommBot
        exact (commutatorElement_eq_one_iff_mul_comm.mp hcommOne).symm)

private theorem theorem_11_case_9_7_split_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ∃ u : ℕ,
        Section9.quotientBarUCardinality U C u ∧
          ((∃ a : ℕ,
            Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a ∧
              Section9.case_9_7_a_pairingVanishingData MF U H0 q) ∨
            Section9.case_9_7_b_data M MF U W1 W2 H0 C p q u) := by
  intro h11
  have h11Full := h11
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨hp, _hqprime, _hpodd, _hqodd, _hpq⟩
  rcases h11 with
    ⟨_h10, hHMF, htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, _h92field⟩
  rcases theorem_11_quotientBarUCardinality_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨u, hBarU⟩
  refine ⟨u, hBarU, ?_⟩
  have h92 : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
    theorem_11_hypothesis_9_2_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  let hp' : Nat.Primes := ⟨p, hp⟩
  have h94 : Section9.hoReductionData M MF U W2 H0 hp' :=
    theorem_11_hoReductionData_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hp h11Full
  have h92Nat :
      Section9.hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := by
    exact Section9.hypothesis_9_2_with_card_W1_sec9 h92
  rcases Section9.theorem_9_6_typeIIIIV_cardinality_source_core_sec9
      M MF U W1 W2 H0 hp' h92Nat h94 htype with
    ⟨hWbar2, hcard⟩
  have hchiefMF : IsChiefFactor (H0.subgroupOf M) (MF.subgroupOf M) := by
    simpa [hHMF] using hchief
  have hp96 :
      ∃ hp'' : Nat.Primes,
        hp''.val = p ∧
          Section9.hoReductionData M MF U W2 H0 hp'' ∧
          Section9.quotientChiefFactorData_9_6 M MF H0 W1 hp'' := by
    refine ⟨hp', rfl, h94, ?_⟩
    exact Section9.quotientChiefFactorData_9_6_of_source_facts
      M MF U W1 W2 H0 hp' h92Nat h94 hchiefMF hWbar2 hcard
  have hCent : Section9.quotientCentralizerIn MF H0 U C :=
    theorem_11_quotientCentralizerIn_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  exact theorem_11_case_9_7_split_of_exact_quotient_centralizer
    M MF H U C C H0 W1 W2 S τ p q u h11Full h92 hp96 hCent hBarU

private theorem theorem_11_case_9_7_split_normalized_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ∃ u : ℕ,
        u = Nat.card U / Nat.card C ∧
          ((∃ a : ℕ,
            Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a ∧
              Section9.case_9_7_a_pairingVanishingData MF U H0 q) ∨
            Section9.case_9_7_b_data M MF U W1 W2 H0 C p q u) := by
  intro h11
  rcases theorem_11_case_9_7_split_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u, hBarU, hsplit⟩
  exact ⟨u, theorem_11_quotientBarUCardinality_eq_card_div U C u hBarU, hsplit⟩


private theorem theorem_11_dade_ASet_of_A0_source_subset
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U : Subgroup G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    Section10.dadeIsometryRelativeToA0SupportedSourceData M MF τ →
      (∀ ⦃Ms : Subgroup G⦄ ⦃A A0 A1 : Set G⦄,
        Section8.notation_8_10_source_data M MF Ms A A0 A1 →
          section16ASet M U ⊆ A0) →
      M ≤ Section2.setNormalizer (section16ASet M U) →
        Section9.dadeIsometryRelativeToASet M U τ := by
  intro hDadeA0 hA0sub hnormA
  rcases hDadeA0 with ⟨Ms, A, A0, A1, H, hNotation, hHypA0, hτ⟩
  have hsub : section16ASet M U ⊆ A0 := hA0sub hNotation
  have hHypA : Section2.Hypothesis2 (section16ASet M U) M H :=
    Section2.hypothesis2_of_subset hHypA0 hsub hnormA
  refine ⟨H, hHypA, ?_⟩
  intro α hαA
  have hrestrict :=
    ((Section2.proposition_2_11 A0 (section16ASet M U) M H)
      hsub hnormA hHypA0).2 hHypA0.subset_L hHypA.subset_L α hαA
  exact (hτ α (Section2.CFOn_mono hsub hαA)).trans hrestrict

/-- Hypothesis `(11.2)` supplies the Section 10 Dade `A₀(M)` package; this
wrapper isolates the source restriction data needed to use PF `(9.5)`'s
Dade package over `A(M)`. -/
private theorem theorem_11_dade_ASet_of_hypothesis_A0_source_subset
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (∀ ⦃Ms : Subgroup G⦄ ⦃A A0 A1 : Set G⦄,
        Section8.notation_8_10_source_data M MF Ms A A0 A1 →
          section16ASet M U ⊆ A0) →
      M ≤ Section2.setNormalizer (section16ASet M U) →
        Section9.dadeIsometryRelativeToASet M U τ := by
  intro h11 hA0sub hnormA
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases h10 with
    ⟨_hMmax, _htype10, _hderived, _hW1M, _hW2M, _hW12M, hDadeA0, _h46,
      _h52⟩
  exact theorem_11_dade_ASet_of_A0_source_subset M MF U τ hDadeA0 hA0sub hnormA

/-- In the Type-P situation, `A(M)` is normalized by `M`.  If the selected
complement lies in `M_sigma`, this follows directly from normality of
`M_sigma`; otherwise the source Type-P bridge supplies the Section 16
`KUData` package used by the standard `A(M)` normalizer theorem. -/
private theorem theorem_11_ASet_le_setNormalizer_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      M ≤ Section2.setNormalizer (section16ASet M U) := by
  intro h11
  have h10 := h11.1
  have hP := h11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM : M ∈ section9MaximalSubgroups G := h10.1
  by_cases hUσ : U ≤ section10Msigma M
  · apply Section8.section2_setNormalizer_le_of_subgroupNormalizer
    classical
    have hconj_mem :
        ∀ {m x : G}, m ∈ M → x ∈ section16ASet M U →
          m * x * m⁻¹ ∈ section16ASet M U := by
      intro m x hm hx
      rcases hx with ⟨_hxHat, hxProd, hxne⟩
      rcases hxProd with ⟨u, huU, s, hsσ, hx_eq⟩
      have hxσ : x ∈ section10Msigma M := by
        rw [← hx_eq]
        exact (section10Msigma M).mul_mem (hUσ huU) hsσ
      have hmNormSigma : m ∈ Subgroup.normalizer (section10Msigma M : Set G) :=
        section12_le_normalizer_msigma (M := M) hm
      have hconjσ : m * x * m⁻¹ ∈ section10Msigma M :=
        (Subgroup.mem_normalizer_iff.mp hmNormSigma x).1 hxσ
      have hconjne : m * x * m⁻¹ ≠ 1 := by
        intro h
        apply hxne
        have h' := congrArg (fun y : G => m⁻¹ * y * m) h
        simpa [mul_assoc] using h'
      exact section16_msigma_nonidentity_mem_ASet_public hM hconjσ hconjne
    intro m hm
    change ∀ x : G, x ∈ section16ASet M U ↔
      m * x * m⁻¹ ∈ section16ASet M U
    intro x
    constructor
    · exact hconj_mem hm
    · intro hx
      have hback := hconj_mem (M.inv_mem hm) hx
      simpa [mul_assoc] using hback
  · have hUne : U ≠ ⊥ := by
      intro hU
      apply hUσ
      rw [hU]
      exact bot_le
    rcases Section8.sourceTypeP_exists_KUData_of_not_le_msigma
        hM hP.1 hUne hUσ hP with ⟨K, hKU⟩
    exact Section8.section2_setNormalizer_le_of_subgroupNormalizer
      (section16_ASet_le_normalizer_public (G := G) hM hKU)

/-- The source PF `(8.10)` set `A₀(M)` contains the visible Type-P set
`A(M)`.  In the late Type III/IV/V notation branch, `A(M)=M'#`; an element
of `section16ASet M U` lies in `U M_sigma`, hence in `M'`, and is nonidentity. -/
private theorem theorem_11_ASet_subset_A0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ∀ ⦃Ms : Subgroup G⦄ ⦃A A0 A1 : Set G⦄,
        Section8.notation_8_10_source_data M MF Ms A A0 A1 →
          section16ASet M U ⊆ A0 := by
  intro h11 Ms A A0 A1 hNotation
  have h10 := h11.1
  have hP := h11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTail :=
    Section10.theorem_10_7_late_source_type_of_hypothesis_10_1_supported_data h10
  have hNot :=
    Section10.section10_source_not_typeI_typeII_of_msChoice_tail
      hNotation.2.2.1 hTail
  rcases hNotation with ⟨hM, _hMF, _hMs, hA1, hBranch⟩
  rcases hBranch with hI | hLateBranch
  · exact False.elim (hNot.1 hI.1)
  · rcases hLateBranch with
      ⟨_Usrc, _W1src, _W2src, _hPsrc, _hType, hA, hA0, hLate⟩
    have hLateEq := hLate hTail
    have hSigmaD : section10Msigma M ≤ ambientDerivedSubgroup M :=
      (section15_theorem15_2_basic_chain (G := G) hM hP.1).2.2.1
    intro x hx
    rcases hx with ⟨_hxHat, hxProd, hxne⟩
    rcases hxProd with ⟨u, huU, s, hsσ, hx_eq⟩
    have hxD : x ∈ ambientDerivedSubgroup M := by
      rw [← hx_eq]
      exact (ambientDerivedSubgroup M).mul_mem
        (hP.2.2.2.2.2.1 huU) (hSigmaD hsσ)
    rw [hA0]
    left
    rw [hLateEq.2, hLateEq.1]
    exact ⟨hxD, hxne⟩

/-- Hypothesis `(11.2)` supplies the exact PF `(9.5)` Dade isometry on
`A(M)`, by restricting its PF `(8.10)` `A₀(M)` isometry along the two source
set facts above. -/
private theorem theorem_11_dade_ASet_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.dadeIsometryRelativeToASet M U τ := by
  intro h11
  exact theorem_11_dade_ASet_of_hypothesis_A0_source_subset
    M MF H U C H0 W1 W2 S τ p q h11
    (theorem_11_ASet_subset_A0_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)
    (theorem_11_ASet_le_setNormalizer_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)


private theorem orthogonalToFinset_of_transformedIrreducibleFamily
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    {W : Subgroup M}
    {R : Finset (Section1.ClassFunction G)}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {χ : Section1.ClassFunction G} :
    transformedIrreducibleFamily R σ →
      Section10.orthogonalToSigmaIrreducibles W σ χ →
        Section5.orthogonalToFinset R χ := by
  intro hR hOrth ψ hψ
  rcases (hR ψ).mp hψ with ⟨ω, hω, rfl⟩
  exact hOrth ω hω


private theorem theorem_11_8_SHC_subset_S
    {G : Type u}
    [Group G]
    [Finite G]
    {M H C : Subgroup G}
    {S SHC : Finset (Section1.ClassFunction M)} :
    section11Subfamily (H ⊔ C) S SHC →
      SHC ⊆ S := by
  intro hSHC χ hχ
  exact ((hSHC.2 χ).mp hχ).1


private theorem theorem_11_8_exists_SHC_transformed_extension_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SHC : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        ∃ S1τ : Finset (Section1.ClassFunction G),
          ∃ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
            transformedSubfamily SHC S1τ τ₁ ∧
              Section7.isCoherentExtension SHC τ τ₁ := by
  intro h11 hSHC
  classical
  have hDD : ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C :=
    theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11
  have hSHCdd :
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S SHC := by
    simpa [hDD] using hSHC
  have hcoh : Section6.coherentFamily SHC τ :=
    theorem_11_5_coherent_secondDerived_subfamily
      M MF H U C H0 W1 W2 S SHC τ p q h11 hSHCdd
  unfold Section6.coherentFamily Section5.definition_5_1_statement
    Section5.IsCoherentTriple at hcoh
  rcases hcoh with ⟨_hsrc, _hnonempty, τ₁, hIso, hVirt, hAgree⟩
  refine ⟨SHC.image τ₁, τ₁, ?_, ⟨hIso, hVirt, hAgree⟩⟩
  intro ψ
  constructor
  · intro hψ
    rcases Finset.mem_image.mp hψ with ⟨χ, hχ, hψeq⟩
    exact ⟨χ, hχ, hψeq.symm⟩
  · rintro ⟨χ, hχ, rfl⟩
    exact Finset.mem_image.mpr ⟨χ, hχ, rfl⟩

private theorem theorem_11_8_exists_uniformData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        ∃ d n : ℕ, ∃ δ : ℤ,
          Section10.uniformMuData W1 W2 j0 μ δSign d n δ := by
  intro h11 hNotation
  rcases h11 with ⟨h10, _hrest⟩
  exact Section10.theorem_10_3_supported M MF W1 W2 (section16HatW W1 W2) W A A0 S τ
    i0 j0 μ δSign ω σ h10 hNotation

private theorem theorem_11_8_exists_initial_source_packages_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ∃ d n : ℕ, ∃ δ : ℤ,
            Section10.uniformMuData W1 W2 j0 μ δSign d n δ ∧
              ∃ u : ℕ,
                u = Nat.card U / Nat.card C ∧
                  ∃ S1τ : Finset (Section1.ClassFunction G),
                    ∃ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
                      transformedSubfamily SHC S1τ τ₁ ∧
                        Section7.isCoherentExtension SHC τ τ₁ := by
  intro h11 hNotation hSHC
  rcases theorem_11_8_exists_uniformData_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S i0 j0 μ δSign ω σ τ p q h11
      hNotation with
    ⟨d, n, δ, hUniform⟩
  rcases theorem_11_case_9_7_split_normalized_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u, hu, _hsplit⟩
  rcases theorem_11_8_exists_SHC_transformed_extension_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ p q h11 hSHC with
    ⟨S1τ, τ₁, hTrans, hExt⟩
  exact ⟨d, n, δ, hUniform, u, hu, S1τ, τ₁, hTrans, hExt⟩

/-- Construct the Section 11 set split `S(C) = S(HC) ∪ (S(C) \ S(HC))`
needed in the final `(11.8)` source core. -/
private theorem theorem_11_8_exists_SC_S2_set_split
    {G : Type u}
    [Group G]
    [Finite G]
    {M H C : Subgroup G}
    {S SHC : Finset (Section1.ClassFunction M)} :
    section11Subfamily (H ⊔ C) S SHC →
      ∃ SC : Finset (Section1.ClassFunction M),
        ∃ S2 : Finset (Section1.ClassFunction M),
          section11Subfamily C S SC ∧
            (∀ χ : Section1.ClassFunction M, χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC) ∧
              SC = SHC ∪ S2 := by
  intro hSHC
  let : Fintype M := Fintype.ofFinite M
  classical
  let SC : Finset (Section1.ClassFunction M) :=
    S.filter fun χ => Section1.subgroupInKernel' χ (C.subgroupOf M)
  let S2 : Finset (Section1.ClassFunction M) :=
    SC.filter fun χ => χ ∉ SHC
  have hC_le_M : C ≤ M := le_sup_right.trans hSHC.1
  have hSC : section11Subfamily C S SC := by
    refine ⟨hC_le_M, ?_⟩
    intro χ
    simp [SC]
  have hS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC := by
    intro χ
    simp [S2]
  have hSHC_subset_SC : SHC ⊆ SC := by
    intro χ hχ
    rcases (hSHC.2 χ).mp hχ with ⟨hχS, hχkerHC⟩
    have hCsub_le_HCsub : C.subgroupOf M ≤ (H ⊔ C).subgroupOf M := by
      intro x hx
      exact Subgroup.mem_subgroupOf.mpr
        (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp hx))
    have hχkerC : Section1.subgroupInKernel' χ (C.subgroupOf M) :=
      Section9.subgroupInKernel'_mono_sec9 hCsub_le_HCsub hχkerHC
    simp [SC, hχS, hχkerC]
  have hSC_eq : SC = SHC ∪ S2 := by
    apply Finset.ext
    intro χ
    constructor
    · intro hχSC
      by_cases hχSHC : χ ∈ SHC
      · exact Finset.mem_union.mpr (Or.inl hχSHC)
      · exact Finset.mem_union.mpr (Or.inr (by simp [S2, hχSC, hχSHC]))
    · intro hχ
      rcases Finset.mem_union.mp hχ with hχSHC | hχS2
      · exact hSHC_subset_SC hχSHC
      · exact (hS2 χ).mp hχS2 |>.1
  exact ⟨SC, S2, hSC, hS2, hSC_eq⟩

/-- Package the currently derivable initial `(11.8)` source inputs together
with the formal `S(C)`/`S2` set split. -/
private theorem theorem_11_8_exists_initial_and_set_source_packages_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ∃ d n : ℕ, ∃ δ : ℤ,
            Section10.uniformMuData W1 W2 j0 μ δSign d n δ ∧
              ∃ u : ℕ,
                u = Nat.card U / Nat.card C ∧
                  ∃ S1τ : Finset (Section1.ClassFunction G),
                    ∃ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
                      transformedSubfamily SHC S1τ τ₁ ∧
                        Section7.isCoherentExtension SHC τ τ₁ ∧
                          ∃ SC : Finset (Section1.ClassFunction M),
                            ∃ S2 : Finset (Section1.ClassFunction M),
                              section11Subfamily C S SC ∧
                                (∀ χ : Section1.ClassFunction M,
                                  χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC) ∧
                                  SC = SHC ∪ S2 := by
  intro h11 hNotation hSHC
  rcases theorem_11_8_exists_initial_source_packages_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ p q
      h11 hNotation hSHC with
    ⟨d, n, δ, hUniform, u, hu, S1τ, τ₁, hTrans, hExt⟩
  rcases theorem_11_8_exists_SC_S2_set_split (M := M) (H := H) (C := C)
      (S := S) (SHC := SHC) hSHC with
    ⟨SC, S2, hSC, hS2, hSCeq⟩
  exact ⟨d, n, δ, hUniform, u, hu, S1τ, τ₁, hTrans, hExt, SC, S2, hSC, hS2,
    hSCeq⟩


/-- The non-base column sum has degree `d |W₁|` from the uniform `(10.3)` data. -/
private theorem theorem_11_8_1_degree_muColumn_of_uniform
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    {M W1 W2 : Subgroup G}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {d n : ℕ}
    {δ : ℤ} :
    Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
      ∀ {j : J}, j ≠ j0 →
        Section1.degree (Section10.muColumn μ j) =
          (d : ℂ) * (Nat.card W1 : ℂ) := by
  intro hUniform j hj
  rcases hUniform with
    ⟨hI, _hJ, _hPrime, _hdpos, _hδ, _hnpos, hdeg, _hsign, _hdn⟩
  calc
    Section1.degree (Section10.muColumn μ j) = ∑ i : I, μ i j 1 := by
      simp [Section1.degree, Section10.muColumn]
    _ = ∑ _i : I, (d : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      simpa [Section1.degree] using hdeg i j hj
    _ = (Fintype.card I : ℂ) * (d : ℂ) := by simp
    _ = (Nat.card W1 : ℂ) * (d : ℂ) := by
      rw [← Nat.card_eq_fintype_card, hI]
    _ = (d : ℂ) * (Nat.card W1 : ℂ) := by ring

/-- Arithmetic part of PF `(11.8.1)`: the Frobenius count forces the sign. -/
private theorem theorem_11_8_1_sign_count_of_uniform_arithmetic
    (q u n s : ℕ)
    (δ : ℤ) :
    Nat.Prime q →
      Odd q →
        (δ = 1 ∨ δ = -1) →
          (u : ℤ) = (n : ℤ) * (q : ℤ) + δ →
            u = s * q + 1 →
              δ = 1 ∧ n = s := by
  intro hqprime hqodd hδ hdn hcount
  subst u
  norm_num at hdn
  rcases hδ with rfl | hδneg
  · constructor
    · rfl
    · have h' : (n : ℤ) * (q : ℤ) = (s : ℤ) * (q : ℤ) := by
        nlinarith [hdn]
      have hnat : n * q = s * q := by
        exact_mod_cast h'
      exact Nat.eq_of_mul_eq_mul_right hqprime.pos hnat
  · subst δ
    exfalso
    have htwo : (2 : ℤ) = ((n : ℤ) - (s : ℤ)) * (q : ℤ) := by
      nlinarith [hdn]
    have hdiv2 : (q : ℤ) ∣ (2 : ℤ) := by
      exact ⟨(n : ℤ) - (s : ℤ), by simpa [mul_comm] using htwo⟩
    have hq2dvd : q ∣ 2 := by
      exact_mod_cast hdiv2
    have hqeq2 : q = 2 := by
      have h2prime : Nat.Prime 2 := by decide
      simpa using (Nat.prime_eq_prime_of_dvd_pow (m := 1) hqprime h2prime hq2dvd)
    subst q
    rcases hqodd with ⟨k, hk⟩
    omega

/-- Source bridge for PF `(11.8.1)`: after setting `u = |U/C|`, the PF `(9.8)`
and `(9.9)` count data identify the Section `(10.3)` parameters `d`, `δ`, and
`n`. -/
public theorem theorem_11_8_1_outputs_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S S1 : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (p q d u n : ℕ)
    (δ : ℤ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
        section11Subfamily (H ⊔ C) S S1 →
          u = Nat.card U / Nat.card C →
            Section11.theorem_11_8_1_characterCountData S1 j0 μ q u →
            d = u ∧
              δ = 1 ∧
              n = S1.card ∧
              n = (u - 1) / q := by
  intro h11 hUniform _hS1 _hu hCount
  have h11Full := h11
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨_hp, hqprime, _hpodd, hqodd, _hpq⟩
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
  rcases hCount with ⟨⟨j, hj, hcolSource⟩, hcount, hS1card⟩
  have hcolUniform :
      Section1.degree (Section10.muColumn μ j) =
        (d : ℂ) * (Nat.card W1 : ℂ) :=
    theorem_11_8_1_degree_muColumn_of_uniform hUniform hj
  have hdegEq : (d : ℂ) * (q : ℂ) = (q * u : ℂ) := by
    have hcolUniformQ :
        Section1.degree (Section10.muColumn μ j) = (d : ℂ) * (q : ℂ) := by
      simpa [hqW1] using hcolUniform
    exact hcolUniformQ.symm.trans hcolSource
  have hnat : d * q = q * u := by
    exact_mod_cast hdegEq
  have hdu : d = u :=
    Nat.eq_of_mul_eq_mul_left hqprime.pos
      (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hnat)
  rcases hUniform with
    ⟨_hI, _hJ, _hPrime, _hdpos, hδsign, _hnpos, _hdeg, _hsign, hdn⟩
  have hdnU : (u : ℤ) = (n : ℤ) * (q : ℤ) + δ := by
    simpa [hdu, hqW1] using hdn
  have hδn :
      δ = 1 ∧ n = S1.card :=
    theorem_11_8_1_sign_count_of_uniform_arithmetic
      q u n S1.card δ hqprime hqodd hδsign hdnU hcount
  exact ⟨hdu, hδn.1, hδn.2, hδn.2.trans hS1card⟩


/-- Proof placeholder for `theorem_11_8_2_statement`. -/
public theorem theorem_11_8_2
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S1 : Finset (Section1.ClassFunction M))
    (S1τ : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (i : I)
    (j : J)
    (d n : ℕ)
    (δ : ℤ)
    : Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
        j ≠ j0 →
          ζ ∈ S1 →
            transformedSubfamily S1 S1τ τ₁ →
              Section7.isCoherentExtension S1 τ τ₁ →
                δ = 1 →
                n = S1.card →
                (∃ X : Section1.ClassFunction G, ∃ a : ℕ,
                  theorem_11_8_2_projectionData S1τ τ τ₁
                    (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                    (σ (ω i j)) (σ (ω i j0)) a n) →
                ∃ X : Section1.ClassFunction G, ∃ a : ℕ,
                  theorem_11_8_2_expansionData S1τ τ τ₁
                    (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                    (σ (ω i j)) (σ (ω i j0)) a n := by
  intro _hNotation _hUniform _hj _hζ _hTrans _hExt _hδ _hn hProjection
  rcases hProjection with ⟨X, a, hproj⟩
  refine ⟨X, a, ?_⟩
  rcases hproj with ⟨hformula, horth, hvirt, habound, hendpoint⟩
  refine ⟨hformula, horth, hvirt, ?_, hendpoint⟩
  omega

private theorem theorem_11_8_exists_ne_base_of_uniform
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    {M : Subgroup G}
    {W1 W2 : Subgroup G}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {d n : ℕ}
    {δ : ℤ}
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ) :
    ∃ j : J, j ≠ j0 := by
  classical
  rcases hUniform with
    ⟨_hI, hJ, hPrime, _hdpos, _hδ, _hnpos, _hdeg, _hsign, _hdn⟩
  have hJcard : Fintype.card J = Nat.card W2 := by
    simpa [Nat.card_eq_fintype_card] using hJ
  have hJgt : 1 < Fintype.card J := by
    simpa [hJcard] using hPrime.one_lt
  exact Fintype.exists_ne_of_one_lt_card hJgt j0

private theorem theorem_11_8_exists_ne_base_row_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    {M MF H U C H0 W1 W2 : Subgroup G}
    {S : Finset (Section1.ClassFunction M)}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {p q d n : ℕ}
    {δ : ℤ}
    (i0 : I) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
        ∃ i : I, i ≠ i0 := by
  intro h11 hUniform
  have h11Full := h11
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨_hp, hqprime, _hpodd, _hqodd, _hpq⟩
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOdd, _h92⟩
  rcases hUniform with
    ⟨hI, _hJ, _hPrime, _hdpos, _hδ, _hnpos, _hdeg, _hsign, _hdn⟩
  have hIcard : Fintype.card I = q := by
    simpa [Nat.card_eq_fintype_card, hqW1] using hI
  have hIgt : 1 < Fintype.card I := by
    rw [hIcard]
    exact hqprime.one_lt
  exact Fintype.exists_ne_of_one_lt_card hIgt i0

private noncomputable def theorem_11_8_3_betaCandidate
    {G : Type u}
    [Group G]
    {I J : Type*}
    {M : Subgroup G}
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction G)
    (ω0 : I → Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (n : ℕ)
    (δ : ℤ)
    (j0 : J) :
    I → J → Section1.ClassFunction G :=
  fun i j =>
    τ (Section10.alphaChar μ ζ n δ j0 i j) -
      (ω i j - ω0 i) + (n : ℂ) • τ₁ ζ

private theorem theorem_11_8_3_betaCandidate_same_row
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {S1 : Finset (Section1.ClassFunction M)}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {ζ : Section1.ClassFunction M}
    {d n : ℕ}
    {δ : ℤ}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ)
    (hδ : δ = 1)
    (_hζ : ζ ∈ S1)
    (_hExt : Section7.isCoherentExtension S1 τ τ₁)
    (i : I)
    {j k : J}
    (hj : j ≠ j0)
    (hk : k ≠ j0) :
    theorem_11_8_3_betaCandidate τ τ₁ μ
        (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0 i j =
      theorem_11_8_3_betaCandidate τ τ₁ μ
        (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0 i k := by
  rcases hUniform with
    ⟨_hI, _hJ, _hPrime, _hdpos, _hδsign, _hnpos, hdeg, hsign, _hdn⟩
  have hdeg_eq : Section1.degree (μ i j) = Section1.degree (μ i k) := by
    rw [hdeg i j hj, hdeg i k hk]
  have h48 := Section10.theorem_4_8_of_section10FourSixNotationSupportedData hNotation
  rcases h48 i j k hj hk hdeg_eq with ⟨_hsupp, _hsign_eq, htau⟩
  have hδj : ((δSign j : ℤ) : ℂ) = (1 : ℂ) := by
    rw [hsign j hj, hδ]
    norm_num
  have htau' :
      τ (μ i j - μ i k) = σ (ω i j) - σ (ω i k) := by
    simpa [hδj] using htau
  have halpha_diff :
      Section10.alphaChar μ ζ n δ j0 i j -
          Section10.alphaChar μ ζ n δ j0 i k =
        μ i j - μ i k := by
    ext x
    simp [Section10.alphaChar]
  have htau_alpha :
      τ (Section10.alphaChar μ ζ n δ j0 i j) -
          τ (Section10.alphaChar μ ζ n δ j0 i k) =
        σ (ω i j) - σ (ω i k) := by
    rw [← map_sub, halpha_diff]
    exact htau'
  have hrewrite :
      τ (Section10.alphaChar μ ζ n δ j0 i j) =
        τ (Section10.alphaChar μ ζ n δ j0 i k) +
          (σ (ω i j) - σ (ω i k)) := by
    rw [sub_eq_iff_eq_add] at htau_alpha
    simpa [add_comm, add_left_comm, add_assoc] using htau_alpha
  rw [theorem_11_8_3_betaCandidate, theorem_11_8_3_betaCandidate, hrewrite]
  ext x
  simp [Pi.add_apply, Pi.sub_apply]
  abel

private theorem theorem_11_8_3_betaCandidate_same_column
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {S1 : Finset (Section1.ClassFunction M)}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {ζ : Section1.ClassFunction M}
    {d n : ℕ}
    {δ : ℤ}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ)
    (hδ : δ = 1)
    (_hζ : ζ ∈ S1)
    (_hExt : Section7.isCoherentExtension S1 τ τ₁)
    (i : I)
    {j : J}
    (hj : j ≠ j0) :
    theorem_11_8_3_betaCandidate τ τ₁ μ
        (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0 i j =
      theorem_11_8_3_betaCandidate τ τ₁ μ
        (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0 i0 j := by
  rcases hUniform with
    ⟨_hI, _hJ, _hPrime, _hdpos, _hδsign, _hnpos, _hdeg, hsign, _hdn⟩
  have h410 := Section10.theorem_4_10_of_section10FourSixNotationSupportedData_local hNotation
  have hδj : ((δSign j : ℤ) : ℂ) = (1 : ℂ) := by
    rw [hsign j hj, hδ]
    norm_num
  have hfour :
      τ (μ i j - μ i0 j - μ i j0 + μ i0 j0) =
        (σ (ω i j) - σ (ω i0 j)) -
          (σ (ω i j0) - σ (ω i0 j0)) := by
    simpa [hδj, one_smul] using h410 i j
  have halpha_diff :
      Section10.alphaChar μ ζ n δ j0 i j -
          Section10.alphaChar μ ζ n δ j0 i0 j =
        μ i j - μ i0 j - μ i j0 + μ i0 j0 := by
    ext x
    simp [Section10.alphaChar, hδ]
    abel
  have htau_alpha :
      τ (Section10.alphaChar μ ζ n δ j0 i j) -
          τ (Section10.alphaChar μ ζ n δ j0 i0 j) =
        (σ (ω i j) - σ (ω i0 j)) -
          (σ (ω i j0) - σ (ω i0 j0)) := by
    rw [← map_sub, halpha_diff]
    exact hfour
  have hrewrite :
      τ (Section10.alphaChar μ ζ n δ j0 i j) =
        τ (Section10.alphaChar μ ζ n δ j0 i0 j) +
          ((σ (ω i j) - σ (ω i0 j)) -
            (σ (ω i j0) - σ (ω i0 j0))) := by
    rw [sub_eq_iff_eq_add] at htau_alpha
    simpa [add_comm, add_left_comm, add_assoc] using htau_alpha
  rw [theorem_11_8_3_betaCandidate, theorem_11_8_3_betaCandidate, hrewrite]
  ext x
  simp [Pi.add_apply, Pi.sub_apply]
  abel

/-- Proof placeholder for `theorem_11_8_3_statement`. -/
public theorem theorem_11_8_3
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S1 : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (d n : ℕ)
    (δ : ℤ)
    : Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
        ζ ∈ S1 →
          Section7.isCoherentExtension S1 τ τ₁ →
            δ = 1 →
            theorem_11_8_3_realityData τ τ₁ μ
              (fun i j => σ (ω i j))
              (fun i => σ (ω i j0))
              ζ n δ j0 →
            ∃ β : I → J → Section1.ClassFunction G,
              theorem_11_8_3_betaData τ τ₁
                (fun i j => Section10.alphaChar μ ζ n δ j0 i j)
                (fun i j => σ (ω i j))
                (fun i => σ (ω i j0))
                ζ n j0 β := by
  intro hNotation hUniform hζ hExt hδ hReal
  let β : I → J → Section1.ClassFunction G :=
    theorem_11_8_3_betaCandidate τ τ₁ μ
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0
  refine ⟨β, ?_⟩
  unfold theorem_11_8_3_betaData
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj
    rfl
  · rcases theorem_11_8_exists_ne_base_of_uniform hUniform with ⟨k, hk⟩
    refine ⟨β i0 k, ?_⟩
    intro i j hj
    calc
      β i j = β i k :=
        theorem_11_8_3_betaCandidate_same_row
          (S1 := S1) hNotation hUniform hδ hζ hExt i hj hk
      _ = β i0 k :=
        theorem_11_8_3_betaCandidate_same_column
          (S1 := S1) hNotation hUniform hδ hζ hExt i hk
  · intro i j hj
    exact hReal i j hj

/-- Proof placeholder for `theorem_11_8_4_statement`. -/
public theorem theorem_11_8_4
    {G : Type u}
    [Group G]
    [Finite G]
    {I : Type*}
    [Fintype I]
    (M : Subgroup G)
    (W : Subgroup M)
    (S1 : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ μ0 : Section1.ClassFunction M)
    (ω0 : I → Section1.ClassFunction W)
    : transformedIrreducibleFamily R σ →
      ζ ∈ S1 →
      Section7.isCoherentExtension S1 τ τ₁ →
      Section5.orthogonalToFinset R
          (τ (μ0 - ζ) - Finset.sum Finset.univ (fun i : I => σ (ω0 i))) →
      theorem_11_8_4_replacementData S1 τ τ₁ ζ μ0 (fun i : I => σ (ω0 i)) →
        τ (μ0 - ζ) =
            Finset.sum Finset.univ (fun i : I => σ (ω0 i)) - τ₁ ζ ∨
          ∃ τ₁' : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
            Section7.isCoherentExtension S1 τ τ₁' ∧
              τ (μ0 - ζ) =
                Finset.sum Finset.univ (fun i : I => σ (ω0 i)) - τ₁' ζ := by
  intro _hR _hζ _hExt _hOrth hReplacement
  rcases hReplacement with ⟨χ, hχ, hchoice⟩
  rcases hchoice with hcurrent | hreplace
  · left
    rw [hχ, hcurrent]
  · rcases hreplace with ⟨τ₁', hExt', hχ'⟩
    right
    refine ⟨τ₁', hExt', ?_⟩
    rw [hχ, hχ']

private theorem theorem_11_8_4_exists_replacement_extension
    {G : Type u}
    [Group G]
    [Finite G]
    {I : Type*}
    [Fintype I]
    (M : Subgroup G)
    (W : Subgroup M)
    (S1 : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ μ0 : Section1.ClassFunction M)
    (ω0 : I → Section1.ClassFunction W) :
    transformedIrreducibleFamily R σ →
      ζ ∈ S1 →
        Section7.isCoherentExtension S1 τ τ₁ →
          Section5.orthogonalToFinset R
            (τ (μ0 - ζ) - Finset.sum Finset.univ (fun i : I => σ (ω0 i))) →
            theorem_11_8_4_replacementData S1 τ τ₁ ζ μ0
              (fun i : I => σ (ω0 i)) →
              ∃ τ₁' : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
                Section7.isCoherentExtension S1 τ τ₁' ∧
                  τ (μ0 - ζ) =
                    Finset.sum Finset.univ (fun i : I => σ (ω0 i)) - τ₁' ζ := by
  intro hR hζ hExt hOrth hReplacement
  rcases theorem_11_8_4 M W S1 R σ τ τ₁ ζ μ0 ω0
      hR hζ hExt hOrth hReplacement with hcurrent | hreplace
  · exact ⟨τ₁, hExt, hcurrent⟩
  · exact hreplace


private theorem theorem_11_8_5_alpha_tau_eq_of_scalarData
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    {W : Type u}
    [Group W]
    [Finite W]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    (S1τ : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (i : I)
    (j : J)
    (ζ μ0 : Section1.ClassFunction M)
    (X : Section1.ClassFunction G)
    (β : I → J → Section1.ClassFunction G)
    (a n : ℕ)
    (δ : ℤ) :
    i ≠ i0 →
      j ≠ j0 →
        theorem_11_8_2_expansionData S1τ τ τ₁
          (Section10.alphaChar μ ζ n δ j0 i j) ζ X
          (σ (ω i j)) (σ (ω i j0)) a n →
        theorem_11_8_3_betaData τ τ₁
          (fun i j => Section10.alphaChar μ ζ n δ j0 i j)
          (fun i j => σ (ω i j))
          (fun i => σ (ω i j0))
          ζ n j0 β →
        τ (μ0 - ζ) =
          Finset.sum Finset.univ (fun i : I => σ (ω i j0)) - τ₁ ζ →
        theorem_11_8_5_scalarData a →
        τ (Section10.alphaChar μ ζ n δ j0 i j) =
          σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ := by
  intro _hi _hj hexp _hbeta _hbase hscalar
  rcases hexp with ⟨hformula, _horth, _hvirt, ha_cases, hendpoint⟩
  rcases hscalar with ⟨ha_even, ha_ne_two⟩
  have ha0 : a = 0 := by
    rcases ha_cases with h0 | h1 | h2
    · exact h0
    · rcases ha_even with ⟨k, hk⟩
      omega
    · exact (ha_ne_two h2).elim
  have hX : X = σ (ω i j) - σ (ω i j0) :=
    hendpoint (Or.inl ha0)
  simpa [ha0, hX, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hformula

private theorem theorem_11_8_alpha_tau_eq_all_rows_of_nonbase
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (α : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction G)
    (ω0 : I → Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (i0 : I)
    (j0 : J)
    (β : I → J → Section1.ClassFunction G)
    (n : ℕ)
    {j : J} :
    j ≠ j0 →
      (∃ k : I, k ≠ i0) →
        theorem_11_8_3_betaData τ τ₁ α ω ω0 ζ n j0 β →
          (∀ i : I, i ≠ i0 →
            τ (α i j) = ω i j - ω0 i - (n : ℂ) • τ₁ ζ) →
            ∀ i : I, τ (α i j) = ω i j - ω0 i - (n : ℂ) • τ₁ ζ := by
  intro hj hrow hbeta hnonbase i
  rcases hrow with ⟨k, hk⟩
  rcases hbeta with ⟨hbeta_formula, hbeta_const, _hbeta_real⟩
  have hbeta_k_zero : β k j = 0 := by
    rw [hbeta_formula k j hj, hnonbase k hk]
    abel
  have hbeta_i_zero : β i j = 0 := by
    rcases hbeta_const with ⟨β0, hβ0⟩
    calc
      β i j = β0 := hβ0 i j hj
      _ = β k j := (hβ0 k j hj).symm
      _ = 0 := hbeta_k_zero
  have hzero :
      τ (α i j) - (ω i j - ω0 i) + (n : ℂ) • τ₁ ζ = 0 := by
    simpa [hbeta_formula i j hj] using hbeta_i_zero
  rw [← sub_eq_zero]
  calc
    τ (α i j) - (ω i j - ω0 i - (n : ℂ) • τ₁ ζ)
        = τ (α i j) - (ω i j - ω0 i) + (n : ℂ) • τ₁ ζ := by
          abel
    _ = 0 := hzero

private theorem theorem_11_8_muColumn_sub_smul_eq_base_add_sum_alpha
    {G : Type u}
    [Group G]
    {I J : Type*}
    [Fintype I]
    {M : Subgroup G}
    (μ : I → J → Section1.ClassFunction M)
    (ζ : Section1.ClassFunction M)
    (j0 j : J)
    (n d : ℕ)
    (δ : ℤ) :
    δ = 1 →
      d = n * Fintype.card I + 1 →
        Section10.muColumn μ j - (d : ℂ) • ζ =
          (Section10.muColumn μ j0 - ζ) +
            Finset.sum Finset.univ
              (fun i : I => Section10.alphaChar μ ζ n δ j0 i j) := by
  intro hδ hd
  ext x
  simp [Section10.muColumn, Section10.alphaChar, hδ, hd, Finset.sum_sub_distrib]
  ring

private theorem theorem_11_8_tau_muColumn_sub_smul_eq_sum_omega
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    {M : Subgroup G}
    {W : Type u}
    [Group W]
    [Finite W]
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (j0 j : J)
    (n d : ℕ)
    (δ : ℤ) :
    δ = 1 →
      d = n * Fintype.card I + 1 →
        τ (Section10.muColumn μ j0 - ζ) =
          Finset.sum Finset.univ (fun i : I => σ (ω i j0)) - τ₁ ζ →
        (∀ i : I,
          τ (Section10.alphaChar μ ζ n δ j0 i j) =
            σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ) →
        τ (Section10.muColumn μ j - (d : ℂ) • ζ) =
          Finset.sum Finset.univ (fun i : I => σ (ω i j)) - (d : ℂ) • τ₁ ζ := by
  intro hδ hd hbase halpha
  have hsum :=
    theorem_11_8_muColumn_sub_smul_eq_base_add_sum_alpha μ ζ j0 j n d δ hδ hd
  calc
    τ (Section10.muColumn μ j - (d : ℂ) • ζ)
        = τ ((Section10.muColumn μ j0 - ζ) +
            Finset.sum Finset.univ
              (fun i : I => Section10.alphaChar μ ζ n δ j0 i j)) := by
          rw [hsum]
    _ = τ (Section10.muColumn μ j0 - ζ) +
          τ (Finset.sum Finset.univ
            (fun i : I => Section10.alphaChar μ ζ n δ j0 i j)) := by
          rw [map_add]
    _ = (Finset.sum Finset.univ (fun i : I => σ (ω i j0)) - τ₁ ζ) +
          Finset.sum Finset.univ
            (fun i : I => σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ) := by
          rw [hbase, map_sum]
          simp [halpha]
    _ = Finset.sum Finset.univ (fun i : I => σ (ω i j)) - (d : ℂ) • τ₁ ζ := by
          ext x
          simp [hd, Finset.sum_sub_distrib, Finset.card_univ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
          ring

private theorem theorem_11_8_6_columnData_of_alpha_formula
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    {M : Subgroup G}
    {W : Type u}
    [Group W]
    [Finite W]
    (S2 : Finset (Section1.ClassFunction M))
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (j0 : J)
    (n d : ℕ)
    (δ : ℤ) :
    δ = 1 →
      d = n * Fintype.card I + 1 →
        τ (Section10.muColumn μ j0 - ζ) =
          Finset.sum Finset.univ (fun i : I => σ (ω i j0)) - τ₁ ζ →
        (∀ i j, j ≠ j0 →
          τ (Section10.alphaChar μ ζ n δ j0 i j) =
            σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ) →
        (∀ j, j ≠ j0 → Section10.muColumn μ j ∈ S2) →
        (∀ j, j ≠ j0 →
          τ₂ (Section10.muColumn μ j) =
            Finset.sum Finset.univ (fun i : I => σ (ω i j))) →
        ∀ j : J, j ≠ j0 →
          Section10.muColumn μ j ∈ S2 ∧
            τ (Section10.muColumn μ j - (d : ℂ) • ζ) =
                τ₂ (Section10.muColumn μ j) - (d : ℂ) • τ₁ ζ ∧
              τ₂ (Section10.muColumn μ j) =
                Finset.sum Finset.univ fun i : I => σ (ω i j) := by
  intro hδ hd hbase halpha hmem hτ₂ j hj
  have hsum :
      τ (Section10.muColumn μ j - (d : ℂ) • ζ) =
        Finset.sum Finset.univ (fun i : I => σ (ω i j)) - (d : ℂ) • τ₁ ζ :=
    theorem_11_8_tau_muColumn_sub_smul_eq_sum_omega
      μ ω σ τ τ₁ ζ j0 j n d δ hδ hd hbase (fun i => halpha i j hj)
  have hτ₂j :
      τ₂ (Section10.muColumn μ j) =
        Finset.sum Finset.univ (fun i : I => σ (ω i j)) :=
    hτ₂ j hj
  refine ⟨hmem j hj, ?_, hτ₂j⟩
  rw [hsum, hτ₂j]

private theorem theorem_11_8_6_contradictionData_of_alpha_formula
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    {M : Subgroup G}
    {W : Type u}
    [Group W]
    [Finite W]
    (SHC S2 SC : Finset (Section1.ClassFunction M))
    (S1τ S2τ : Finset (Section1.ClassFunction G))
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W)
    (n d : ℕ)
    (δ : ℤ) :
    (∀ χ : Section1.ClassFunction M, χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC) →
      SC = SHC ∪ S2 →
        transformedSubfamily SHC S1τ τ₁ →
          transformedSubfamily S2 S2τ τ₂ →
            Section5.orthogonalFinsets S1τ S2τ →
              Section6.coherentFamily S2 τ →
                δ = 1 →
                  d = n * Fintype.card I + 1 →
                    τ (Section10.muColumn μ j0 - ζ) =
                      Finset.sum Finset.univ (fun i : I => σ (ω i j0)) - τ₁ ζ →
                    (∀ i j, j ≠ j0 →
                      τ (Section10.alphaChar μ ζ n δ j0 i j) =
                        σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ) →
                    (∀ j, j ≠ j0 → Section10.muColumn μ j ∈ S2) →
                    (∀ j, j ≠ j0 →
                      τ₂ (Section10.muColumn μ j) =
                        Finset.sum Finset.univ (fun i : I => σ (ω i j))) →
                    theorem_11_8_6_contradictionData SHC S2 SC S1τ S2τ σ τ τ₁ τ₂ ζ j0 μ ω d := by
  intro hS2 hSC htrans1 htrans2 horth hcoh hδ hd hbase halpha hmem hτ₂
  refine ⟨hS2, hSC, htrans1, htrans2, horth, hcoh, ?_⟩
  exact theorem_11_8_6_columnData_of_alpha_formula
    S2 μ ω σ τ τ₁ τ₂ ζ j0 n d δ hδ hd hbase halpha hmem hτ₂

/-- Proof placeholder for `theorem_11_8_6_statement`. -/
public theorem theorem_11_8_6
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (S SHC S2 SC : Finset (Section1.ClassFunction M))
    (S1τ S2τ : Finset (Section1.ClassFunction G))
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d : ℕ)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        section11Subfamily C S SC →
          theorem_11_8_6_contradictionData SHC S2 SC S1τ S2τ σ τ τ₁ τ₂ ζ j0 μ ω d →
            ¬ Section6.coherentFamily SC τ := by
  intro h11 _hSHC hSC _hdata
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11).2.2
  have hSC' : section11Subfamily (H0 ⊔ C) S SC := by
    simpa [hH0bot] using hSC
  exact theorem_11_3 M MF H U C H0 W1 W2 S SC τ p q h11 hSC'

private theorem theorem_11_8_nonorthogonality_of_coherent_SC_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (S SHC S2 SC : Finset (Section1.ClassFunction M))
    (R S1τ S2τ : Finset (Section1.ClassFunction G))
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d : ℕ)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        section11Subfamily C S SC →
          theorem_11_8_6_contradictionData SHC S2 SC S1τ S2τ σ τ τ₁ τ₂ ζ j0 μ ω d →
            (Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun i : I => σ (ω i j0))) →
              Section6.coherentFamily SC τ) →
              theorem_11_8_nonorthogonality R τ ζ (Section10.muColumn μ j0)
                (fun i : I => σ (ω i j0)) := by
  intro h11 hSHC hSC hData hcoh_of_orth horth
  have hnotSC : ¬ Section6.coherentFamily SC τ :=
    theorem_11_8_6 M MF H U C H0 W1 W2 W S SHC S2 SC S1τ S2τ σ τ τ₁ τ₂ ζ p q d
      j0 μ ω h11 hSHC hSC hData
  exact hnotSC (hcoh_of_orth horth)

private theorem theorem_11_8_core_of_source_data
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC S2 SC : Finset (Section1.ClassFunction M))
    (R S1τ S2τ : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d u n : ℕ)
    (δ : ℤ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          section11Subfamily C S SC →
            ζ ∈ SHC →
              transformedIrreducibleFamily R σ →
                Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
                  u = Nat.card U / Nat.card C →
                    theorem_11_8_1_characterCountData SHC j0 μ q u →
                      transformedSubfamily SHC S1τ τ₁ →
                        Section7.isCoherentExtension SHC τ τ₁ →
                          theorem_11_8_3_realityData τ τ₁ μ
                            (fun i j => σ (ω i j))
                            (fun i => σ (ω i j0))
                            ζ n δ j0 →
                            τ (Section10.muColumn μ j0 - ζ) =
                              Finset.sum Finset.univ (fun i : I => σ (ω i j0)) -
                                τ₁ ζ →
                              (∀ i j, j ≠ j0 →
                                ∃ X : Section1.ClassFunction G, ∃ a : ℕ,
                                  theorem_11_8_2_projectionData S1τ τ τ₁
                                    (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                                    (σ (ω i j)) (σ (ω i j0)) a n) →
                                (∀ i j, i ≠ i0 → j ≠ j0 →
                                  ∀ X : Section1.ClassFunction G, ∀ a : ℕ,
                                    theorem_11_8_2_expansionData S1τ τ τ₁
                                      (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                                      (σ (ω i j)) (σ (ω i j0)) a n →
                                      theorem_11_8_5_scalarData a) →
                                  (∀ χ : Section1.ClassFunction M,
                                    χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC) →
                                    SC = SHC ∪ S2 →
                                      transformedSubfamily S2 S2τ τ₂ →
                                        Section5.orthogonalFinsets S1τ S2τ →
                                          Section6.coherentFamily S2 τ →
                                            (∀ j, j ≠ j0 →
                                              Section10.muColumn μ j ∈ S2) →
                                              (∀ j, j ≠ j0 →
                                                τ₂ (Section10.muColumn μ j) =
                                                  Finset.sum Finset.univ
                                                    (fun i : I => σ (ω i j))) →
                                                (Section5.orthogonalToFinset R
                                                    (τ (Section10.muColumn μ j0 - ζ) -
                                                      Finset.sum Finset.univ
                                                        (fun i : I => σ (ω i j0))) →
                                                  Section6.coherentFamily SC τ) →
                                                  theorem_11_8_nonorthogonality R τ ζ
                                                    (Section10.muColumn μ j0)
                                                    (fun i : I => σ (ω i j0)) := by
  intro h11 hNotation hSHC hSCsub hζ hR hUniform hu hCount hTrans1 hExt hReality
    hbase hProjection hScalar hS2 hSC hTrans2 hOrth hCohS2 hmem hτ₂ hcoh_of_orth
  have h11Full := h11
  rcases theorem_11_8_1_outputs_of_hypothesis M MF H U C H0 W1 W2 S SHC τ j0 μ δSign
      p q d u n δ h11 hUniform hSHC hu hCount with
    ⟨hdu, hδ, hncard, _hnquot⟩
  have hIcard : Fintype.card I = q := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOdd, _h92⟩
    rcases hUniform with
      ⟨hI, _hJ, _hPrime, _hdpos, _hδsign, _hnpos, _hdeg, _hsign, _hdn⟩
    simpa [Nat.card_eq_fintype_card, hqW1] using hI
  rcases hCount with ⟨_hcol, hcount, _hcardquot⟩
  have hd_sum : d = n * Fintype.card I + 1 := by
    rw [hdu, hIcard, hncard, hcount]
  rcases theorem_11_8_3 M W1 W2 W A A0 SHC i0 j0 μ δSign ω σ τ τ₁ ζ d n δ
      hNotation hUniform hζ hExt hδ hReality with
    ⟨β, hBeta⟩
  have hrow : ∃ i : I, i ≠ i0 :=
    theorem_11_8_exists_ne_base_row_of_hypothesis (M := M) (MF := MF) (H := H)
      (U := U) (C := C) (H0 := H0) (W1 := W1) (W2 := W2) (S := S)
      (τ := τ) (j0 := j0) (μ := μ) (δSign := δSign) (p := p) (q := q)
      (d := d) (n := n) (δ := δ) i0 h11Full hUniform
  have hnonbase :
      ∀ i : I, i ≠ i0 → ∀ j : J, j ≠ j0 →
        τ (Section10.alphaChar μ ζ n δ j0 i j) =
          σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ := by
    intro i hi j hj
    rcases hProjection i j hj with ⟨X, a, hproj⟩
    rcases theorem_11_8_2 M W1 W2 W A A0 SHC S1τ i0 j0 μ δSign ω σ τ τ₁ ζ
        i j d n δ hNotation hUniform hj hζ hTrans1 hExt hδ hncard ⟨X, a, hproj⟩ with
      ⟨X', a', hexp⟩
    exact theorem_11_8_5_alpha_tau_eq_of_scalarData S1τ i0 j0 τ τ₁ μ ω σ
      i j ζ (Section10.muColumn μ j0) X' β a' n δ hi hj hexp hBeta hbase
      (hScalar i j hi hj X' a' hexp)
  have halpha :
      ∀ i j, j ≠ j0 →
        τ (Section10.alphaChar μ ζ n δ j0 i j) =
          σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁ ζ := by
    intro i j hj
    exact theorem_11_8_alpha_tau_eq_all_rows_of_nonbase τ τ₁
      (fun i j => Section10.alphaChar μ ζ n δ j0 i j)
      (fun i j => σ (ω i j))
      (fun i => σ (ω i j0)) ζ i0 j0 β n (j := j) hj hrow hBeta
      (fun i hi => hnonbase i hi j hj) i
  have hData :
      theorem_11_8_6_contradictionData SHC S2 SC S1τ S2τ σ τ τ₁ τ₂ ζ j0 μ ω d :=
    theorem_11_8_6_contradictionData_of_alpha_formula SHC S2 SC S1τ S2τ σ τ
      τ₁ τ₂ ζ j0 μ ω n d δ hS2 hSC hTrans1 hTrans2 hOrth hCohS2 hδ
      hd_sum hbase halpha hmem hτ₂
  exact theorem_11_8_nonorthogonality_of_coherent_SC_bridge
    M MF H U C H0 W1 W2 W S SHC S2 SC R S1τ S2τ σ τ τ₁ τ₂ ζ p q d j0 μ ω
    h11Full hSHC hSCsub hData hcoh_of_orth

/-- Assembly wrapper for public `(11.8)` after the initial packages have been
derived from Hypothesis `(11.2)`.  The remaining input is exactly the source
payload still missing from the public proof: the character count, projection,
scalar, and final coherence-transfer data. -/
private theorem theorem_11_8_of_source_data_after_initial_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (∀ (d n u : ℕ) (δ : ℤ),
      Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
        u = Nat.card U / Nat.card C →
          ∀ S1τ : Finset (Section1.ClassFunction G),
            ∀ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
              transformedSubfamily SHC S1τ τ₁ →
                Section7.isCoherentExtension SHC τ τ₁ →
                  ∀ SC S2 : Finset (Section1.ClassFunction M),
                    section11Subfamily C S SC →
                      (∀ χ : Section1.ClassFunction M,
                        χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC) →
                        SC = SHC ∪ S2 →
                          theorem_11_8_1_characterCountData SHC j0 μ q u ∧
                          (Section5.orthogonalToFinset R
                              (τ (Section10.muColumn μ j0 - ζ) -
                                Finset.sum Finset.univ
                                  (fun i : I => σ (ω i j0))) →
                          ∃ τ₁' :
                                Section1.ClassFunction M →ₗ[ℂ]
                                  Section1.ClassFunction G,
                            Section7.isCoherentExtension SHC τ τ₁' ∧
                            theorem_11_8_3_realityData τ τ₁' μ
                              (fun i j => σ (ω i j))
                              (fun i => σ (ω i j0))
                              ζ n δ j0 ∧
                            τ (Section10.muColumn μ j0 - ζ) =
                              Finset.sum Finset.univ (fun i : I => σ (ω i j0)) -
                                τ₁' ζ ∧
                            (∀ i j, j ≠ j0 →
                              ∃ X : Section1.ClassFunction G, ∃ a : ℕ,
                                theorem_11_8_2_projectionData (SHC.image τ₁') τ τ₁'
                                  (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                                  (σ (ω i j)) (σ (ω i j0)) a n) ∧
                            (∀ i j, i ≠ i0 → j ≠ j0 →
                              ∀ X : Section1.ClassFunction G, ∀ a : ℕ,
                                theorem_11_8_2_expansionData (SHC.image τ₁') τ τ₁'
                                  (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                                  (σ (ω i j)) (σ (ω i j0)) a n →
                                  theorem_11_8_5_scalarData a) ∧
                            ∃ S2τ : Finset (Section1.ClassFunction G),
                              ∃ τ₂ :
                                  Section1.ClassFunction M →ₗ[ℂ]
                                    Section1.ClassFunction G,
                                transformedSubfamily S2 S2τ τ₂ ∧
                                  Section5.orthogonalFinsets (SHC.image τ₁') S2τ ∧
                                  Section6.coherentFamily S2 τ ∧
                                  (∀ j, j ≠ j0 → Section10.muColumn μ j ∈ S2) ∧
                                  (∀ j, j ≠ j0 →
                                    τ₂ (Section10.muColumn μ j) =
                                      Finset.sum Finset.univ
                                        (fun i : I => σ (ω i j))) ∧
                                  Section6.coherentFamily SC τ)) →
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
        Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
          section11Subfamily (H ⊔ C) S SHC →
            ζ ∈ SHC →
              transformedIrreducibleFamily R σ →
                theorem_11_8_nonorthogonality R τ ζ (Section10.muColumn μ j0)
                  (fun i : I => σ (ω i j0)) := by
  intro hsource h11 hNotation hSHC hζ hR
  rcases theorem_11_8_exists_initial_and_set_source_packages_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ p q
      h11 hNotation hSHC with
    ⟨d, n, δ, hUniform, u, hu, S1τ, τ₁, hTrans1, hExt, SC, S2, hSCsub, hS2,
      hSCeq⟩
  rcases hsource d n u δ hUniform hu S1τ τ₁ hTrans1 hExt SC S2 hSCsub hS2
      hSCeq with
    ⟨hCount, hsource_of_orth⟩
  intro horth
  rcases hsource_of_orth horth with
    ⟨τ₁', hExt', hReality, hbase, hProjection, hScalar,
      S2τ, τ₂, hTrans2, hOrth, hCohS2, hmem, hτ₂, hCohSC⟩
  have hTrans1' : transformedSubfamily SHC (SHC.image τ₁') τ₁' := by
    intro ψ
    constructor
    · intro hψ
      rcases Finset.mem_image.mp hψ with ⟨χ, hχ, hχψ⟩
      exact ⟨χ, hχ, hχψ.symm⟩
    · rintro ⟨χ, hχ, rfl⟩
      exact Finset.mem_image.mpr ⟨χ, hχ, rfl⟩
  exact (theorem_11_8_core_of_source_data
    M MF H U C H0 W1 W2 W A A0 S SHC S2 SC R (SHC.image τ₁') S2τ
    i0 j0 μ δSign ω σ τ
    τ₁' τ₂ ζ p q d u n δ h11 hNotation hSHC hSCsub hζ hR hUniform hu hCount
    hTrans1' hExt' hReality hbase hProjection hScalar hS2 hSCeq hTrans2 hOrth
    hCohS2 hmem hτ₂ (fun _ => hCohSC)) horth

/-- The base PF `(9.5)` family `S(H0)`, retained together with its
containment in the Section 10 family. -/
private theorem theorem_11_8_1_exists_base_kernel_family_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q) :
    ∃ SH0 : Finset (Section1.ClassFunction M),
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 ∧
        SH0 ⊆ S := by
  classical
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11).2.2
  have hMFleD : MF ≤ ambientDerivedSubgroup M := by
    rcases h11 with
      ⟨_h10, hHMF, _htype, hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, _h92⟩
    simpa [hHMF] using hHleD
  have hH0leD : H0 ≤ ambientDerivedSubgroup M := by
    rw [hH0bot]
    exact bot_le
  have hderived : Section10.derivedInducedFamily M S := by
    rcases h11 with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, _h92⟩
    rcases h10 with
      ⟨_hMmax, _htype10, hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46,
        _h52⟩
    exact hderived
  have hderivedAmbient : ∀ χ : Section1.ClassFunction M,
      χ ∈ S ↔
        ∃ θ : Section1.ClassFunction ((ambientDerivedSubgroup M).subgroupOf M),
          Section1.IsIrreducibleCharacterOnGroup θ ∧
            θ ≠ Section1.principalCharacter
              ((ambientDerivedSubgroup M).subgroupOf M) ∧
            χ = Section1.inducedCF ((ambientDerivedSubgroup M).subgroupOf M) θ := by
    intro χ
    rw [section15_ambientDerived_subgroupOf_eq]
    exact hderived χ
  let SH0 : Finset (Section1.ClassFunction M) :=
    S.filter fun χ =>
      ∃ θ : Section1.ClassFunction ((ambientDerivedSubgroup M).subgroupOf M),
        Section1.IsIrreducibleCharacterOnGroup θ ∧
          ¬ Section1.subgroupInKernel' θ
            ((MF.subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) ∧
          Section1.subgroupInKernel' θ
            ((H0.subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) ∧
          χ = Section1.inducedCF ((ambientDerivedSubgroup M).subgroupOf M) θ
  have hSH0 :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 := by
    rw [Section9.kernelInducedFamily]
    refine ⟨hH0leD, hMFleD, ?_⟩
    intro χ
    constructor
    · exact fun hχ => (Finset.mem_filter.mp hχ).2
    · intro hχ
      rcases hχ with ⟨θ, hθirr, hθnotMF, hθkerH0, hχeq⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ⟨θ, hθirr, hθnotMF, hθkerH0, hχeq⟩⟩
      have hθne :
          θ ≠ Section1.principalCharacter
            ((ambientDerivedSubgroup M).subgroupOf M) := by
        intro hθprincipal
        apply hθnotMF
        rw [hθprincipal]
        intro a
        rfl
      exact (hderivedAmbient χ).mpr ⟨θ, hθirr, hθne, hχeq⟩
  exact ⟨SH0, hSH0, by
    intro χ hχ
    exact (Finset.mem_filter.mp hχ).1⟩

/-- The `p - 1` reducible characters supplied by PF `(9.8)` or `(9.9)`
are exactly the non-base Section 10 columns. -/
private theorem theorem_11_8_all_nonbase_muColumn_mem_reducible_family
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SH0 R : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q degree : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSH0sub : SH0 ⊆ S)
    (hRcard : R.card = p - 1)
    (hRdata : Section9.reducibleCharacterSubfamilyData M SH0 R degree) :
    ∀ j : J, j ≠ j0 → Section10.muColumn μ j ∈ R := by
  classical
  have h10 := h11.1
  have hpW2 : p = Nat.card W2 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, hpW2, _hqW1, _hPDef, _hOdd, _h92⟩
    exact hpW2
  have hJcard : Nat.card J = Nat.card W2 :=
    Section10.uniformMu_card_J_eq_card_W2_of_hypothesis_10_1_supported_data
      h10 hNotation
  rcases
      Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
        hNotation with
    ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
  rcases hFull with
    ⟨h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A, hFullRest⟩
  rcases hFullRest with
    ⟨hω, h43b, _h43c, _h43d, h45a, h45b, _hTauCyc, _hTauA0,
      _hTauIso, _hTauPunct, _hTauVirt, _hAmbientColumn⟩
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) S :=
    Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data h10
  let RedS : Finset (Section1.ClassFunction M) :=
    S.filter fun χ => ¬ Section1.IsIrreducibleCharacterOnGroup χ
  let Columns : Finset (Section1.ClassFunction M) :=
    (Finset.univ.erase j0).image (Section10.muColumn μ)
  have hRedSsubColumns : RedS ⊆ Columns := by
    intro χ hχ
    have hχpair :
        χ ∈ S ∧ ¬ Section1.IsIrreducibleCharacterOnGroup χ := by
      simpa [RedS] using hχ
    rcases Section5.theorem_5_3_b_nonbase_piColumn_pf53
        hω h43b h45a h45b hInd ⟨χ, hχpair.1⟩ hχpair.2 with
      ⟨j, hj, hχeq⟩
    exact Finset.mem_image.mpr ⟨j, by simp [hj], by
      simpa [Section10.muColumn, Section4Scratch.piColumn] using hχeq.symm⟩
  have hColumnInj : Function.Injective (Section10.muColumn μ) := by
    intro x y h
    apply (Section5.piColumn_injective_pf58 hω h43b)
    simpa [Section10.muColumn, Section4Scratch.piColumn] using h
  have hColumnsCard : Columns.card = p - 1 := by
    calc
      Columns.card = (Finset.univ.erase j0).card :=
        Finset.card_image_of_injective _ hColumnInj
      _ = Fintype.card J - 1 := by simp
      _ = Nat.card J - 1 := by rw [Nat.card_eq_fintype_card]
      _ = Nat.card W2 - 1 := by rw [hJcard]
      _ = p - 1 := by rw [hpW2]
  have hRsubRedS : R ⊆ RedS := by
    intro χ hχR
    have hχSH0 := hRdata.1 hχR
    have hχred := (hRdata.2.1 χ hχR).1
    simp [RedS, hSH0sub hχSH0, hχred]
  have hRedSCard : RedS.card = p - 1 := by
    have hupper : RedS.card ≤ p - 1 := by
      rw [← hColumnsCard]
      exact Finset.card_le_card hRedSsubColumns
    have hlower : p - 1 ≤ RedS.card := by
      rw [← hRcard]
      exact Finset.card_le_card hRsubRedS
    omega
  have hReqRedS : R = RedS :=
    Finset.eq_of_subset_of_card_le hRsubRedS (by rw [hRcard, hRedSCard])
  intro j hj
  have hmuS : Section10.muColumn μ j ∈ S :=
    Section10.muColumn_mem_of_hypothesis_10_1_supported_and_section10FourSixNotationSupportedData
      h10 hNotation hj
  have hmuRed :
      ¬ Section1.IsIrreducibleCharacterOnGroup (Section10.muColumn μ j) := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using
      (Section5.piColumn_not_irreducible_pf53 h46 hω h43b j)
  have hmuRedS : Section10.muColumn μ j ∈ RedS := by
    simp [RedS, hmuS, hmuRed]
  simpa [hReqRedS] using hmuRedS

/-- Existential form of the complete reducible-column classification, used by
PF `(11.8.1)` to select a degree witness. -/
private theorem theorem_11_8_1_exists_nonbase_muColumn_mem_reducible_family
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SH0 R : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q degree : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSH0sub : SH0 ⊆ S)
    (hRcard : R.card = p - 1)
    (hRdata : Section9.reducibleCharacterSubfamilyData M SH0 R degree) :
    ∃ j : J, j ≠ j0 ∧ Section10.muColumn μ j ∈ R := by
  have hp : Nat.Prime p := h11.2.2.2.2.2.2.2.2.1
  have hpW2 : p = Nat.card W2 := h11.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJcard : Nat.card J = Nat.card W2 :=
    Section10.uniformMu_card_J_eq_card_W2_of_hypothesis_10_1_supported_data
      h11.1 hNotation
  have hJgt : 1 < Fintype.card J := by
    rw [← Nat.card_eq_fintype_card, hJcard, ← hpW2]
    exact hp.one_lt
  rcases Fintype.exists_ne_of_one_lt_card hJgt j0 with ⟨j, hj⟩
  exact ⟨j, hj,
    theorem_11_8_all_nonbase_muColumn_mem_reducible_family
      M MF H U C H0 W1 W2 W A A0 S SH0 R i0 j0 μ δSign ω σ τ
      p q degree h11 hNotation hSH0sub hRcard hRdata j hj⟩

/-- A PF9 kernel-induced family for `H0 C` lies in the Section 11 family
`S(C)`.  Under PF `(11.7)`, `H0 = 1`, and the inducing-character kernel
transfers through induction by PF `(1.6.a)`. -/
private theorem theorem_11_8_6_kernel_family_subset_SC_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SH0C SC : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hSH0C :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ C) SH0C)
    (hSH0CsubS : SH0C ⊆ S)
    (hSC : section11Subfamily C S SC) :
    SH0C ⊆ SC := by
  intro χ hχ
  apply (hSC.2 χ).mpr
  refine ⟨hSH0CsubS hχ, ?_⟩
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11).2.2
  have hCnormal : (C.subgroupOf M).Normal :=
    theorem_11_3_C_normal_subgroupOf_M_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hDnormal :
      ((ambientDerivedSubgroup M).subgroupOf M).Normal := by
    simpa using
      (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
  let : (C.subgroupOf M).Normal := hCnormal
  let : ((ambientDerivedSubgroup M).subgroupOf M).Normal := hDnormal
  have hCleD : C ≤ ambientDerivedSubgroup M := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, hUleD, hCeq, _hrest⟩
    have hCleU : C ≤ U := by
      rw [hCeq]
      exact inf_le_left
    exact hCleU.trans hUleD
  have hCsubD :
      C.subgroupOf M ≤ (ambientDerivedSubgroup M).subgroupOf M := by
    intro x hx
    exact Subgroup.mem_subgroupOf.mpr (hCleD (Subgroup.mem_subgroupOf.mp hx))
  rcases (hSH0C.2.2 χ).mp hχ with
    ⟨θ, hθirr, _hθnotMF, hθker, hχeq⟩
  have hθkerC :
      Section1.subgroupInKernel' θ
        ((C.subgroupOf M).subgroupOf
          ((ambientDerivedSubgroup M).subgroupOf M)) := by
    refine Section9.subgroupInKernel'_mono_sec9
      (A := (C.subgroupOf M).subgroupOf
        ((ambientDerivedSubgroup M).subgroupOf M))
      (B := ((H0 ⊔ C).subgroupOf M).subgroupOf
        ((ambientDerivedSubgroup M).subgroupOf M)) ?_ ?_
    · intro x hx
      apply Subgroup.mem_subgroupOf.mpr
      apply Subgroup.mem_sup_right
      exact Subgroup.mem_subgroupOf.mp hx
    · simpa [hH0bot] using hθker
  rcases hθirr with ⟨n, ρ, _hρirr, hθeq⟩
  subst θ
  rw [hχeq]
  exact (Section1.proposition_1_6_a
    ((ambientDerivedSubgroup M).subgroupOf M) (C.subgroupOf M)
    hCsubD ρ).mp hθkerC

/-- PF `(9.8)` and `(9.9)`, with their distinct kernel subfamilies kept
separate from `S(HC)`, give a non-base column of degree `q*u`. -/
private theorem theorem_11_8_1_exists_nonbase_column_degree_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hu : u = Nat.card U / Nat.card C) :
    ∃ j : J, j ≠ j0 ∧
      Section1.degree (Section10.muColumn μ j) = (q * u : ℂ) := by
  classical
  rcases theorem_11_8_1_exists_base_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨SH0, hSH0, hSH0sub⟩
  have hUleD : U ≤ ambientDerivedSubgroup M := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, _h92⟩
    exact hUleD
  have hCleU : C ≤ U := by
    have hCeq : C = subgroupCentralizerIn U H := by
      rcases h11 with
        ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
          _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOdd, _h92⟩
      exact hCeq
    rw [hCeq]
    exact inf_le_left
  have hH0leD : H0 ≤ ambientDerivedSubgroup M := hSH0.1
  let SH0C : Finset (Section1.ClassFunction M) :=
    Section9.kernelInducedSubfamily_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0
  have hSH0C :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ C) SH0C :=
    Section9.kernelInducedFamily_subfamily_of_le_sec9
      M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ C) SH0
      (sup_le hH0leD (hCleU.trans hUleD)) le_sup_left hSH0
  rcases theorem_11_quotientBarUCardinality_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u0, hBarU0⟩
  have hu0 : u0 = u :=
    theorem_11_quotientBarUCardinality_eq_card_div U C u0 hBarU0 |>.trans hu.symm
  have hBarU : Section9.quotientBarUCardinality U C u := by
    simpa [hu0] using hBarU0
  rcases theorem_11_case_9_7_split_normalized_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u1, hu1, hsplit⟩
  have hu1u : u1 = u := hu1.trans hu.symm
  rcases hsplit with hcaseA | hcaseB
  · rcases hcaseA with ⟨a, hcaseA, _hpairing⟩
    let Uprime : Subgroup G := (_root_.commutator U).map U.subtype
    let SH0U : Finset (Section1.ClassFunction M) :=
      Section9.kernelInducedSubfamily_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0
    have hUprimeleU : Uprime ≤ U := by
      intro x hx
      rcases hx with ⟨y, _hy, rfl⟩
      exact y.property
    have hSH0U :
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
          (H0 ⊔ Uprime) SH0U :=
      Section9.kernelInducedFamily_subfamily_of_le_sec9
        M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Uprime) SH0
        (sup_le hH0leD (hUprimeleU.trans hUleD)) le_sup_left hSH0
    have h98 := Section9.theorem_9_8
      M MF U W1 W2 H0 C Uprime p q a u SH0 SH0C SH0U
      hcaseA hBarU rfl hSH0 hSH0C hSH0U
    rcases h98.2 with
      ⟨_hdegreeDiv, _hunderlyingDiv, _hBarU, hreducible, _hlinHC, _hSH0U⟩
    rcases hreducible with ⟨R, hRcard, hRdata, _hRsub, _hlinear⟩
    rcases theorem_11_8_1_exists_nonbase_muColumn_mem_reducible_family
        M MF H U C H0 W1 W2 W A A0 S SH0 R i0 j0 μ δSign ω σ τ
        p q (q * u) h11 hNotation hSH0sub hRcard hRdata with
      ⟨j, hj, hjR⟩
    exact ⟨j, hj, by
      simpa [Nat.cast_mul] using
        (hRdata.2.1 (Section10.muColumn μ j) hjR).2⟩
  · have hcaseB' :
        Section9.case_9_7_b_data M MF U W1 W2 H0 C p q u := by
      simpa [hu1u] using hcaseB
    let Cprime : Subgroup G := (_root_.commutator C).map C.subtype
    let SH0Cprime : Finset (Section1.ClassFunction M) :=
      Section9.kernelInducedSubfamily_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0
    have hCprimeleC : Cprime ≤ C := by
      intro x hx
      rcases hx with ⟨y, _hy, rfl⟩
      exact y.property
    have hSH0Cprime :
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
          (H0 ⊔ Cprime) SH0Cprime :=
      Section9.kernelInducedFamily_subfamily_of_le_sec9
        M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Cprime) SH0
        (sup_le hH0leD (hCprimeleC.trans (hCleU.trans hUleD)))
        le_sup_left hSH0
    have h99 := Section9.theorem_9_9
      M MF U W1 W2 H0 C Cprime p q u SH0 SH0C SH0Cprime
      hcaseB' rfl hSH0 hSH0C hSH0Cprime
    rcases h99.2 with
      ⟨_hdegreeDiv, _hdegreeInduced, hreducible, _hnoirreducible⟩
    rcases hreducible with ⟨R, hRcard, hRdata, _hRsub⟩
    rcases theorem_11_8_1_exists_nonbase_muColumn_mem_reducible_family
        M MF H U C H0 W1 W2 W A A0 S SH0 R i0 j0 μ δSign ω σ τ
        p q (q * u) h11 hNotation hSH0sub hRcard hRdata with
      ⟨j, hj, hjR⟩
    exact ⟨j, hj, by
      simpa [Nat.cast_mul] using
        (hRdata.2.1 (Section10.muColumn μ j) hjR).2⟩

/-- The Frobenius orbit count in the first paragraph of PF `(11.8)`:
`S(HC)` has `(u - 1) / q` members and hence `u = |S(HC)|q + 1`. -/
private theorem theorem_11_8_1_subfamily_count_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SHC : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hu : u = Nat.card U / Nat.card C) :
    SHC.card = (u - 1) / q ∧ u = SHC.card * q + 1 := by
  classical
  let K : Subgroup M := derivedSubgroup M
  let A : Subgroup M :=
    (ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M
  let R : Subgroup M := W1.subgroupOf M
  have hDD : ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C :=
    theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11
  have hSHCdd :
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S SHC := by
    simpa [hDD] using hSHC
  have hSA : Section6.inducedKernelFamily K A SHC := by
    dsimp [K, A]
    exact theorem_11_5_secondDerived_inducedKernelFamily_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ p q h11 hSHCdd
  have hAnorm : A.Normal := by
    dsimp [A]
    exact (theorem_11_5_secondDerived_normalIn_M M).2
  let : A.Normal := hAnorm
  have : K.Normal := by
    dsimp [K]
    infer_instance
  have hDDnorm :
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).Normal :=
    (theorem_11_5_secondDerived_normalIn_M M).2
  have hcomm : IsMulCommutative (K ⧸ A.subgroupOf K) := by
    exact theorem_11_5_secondDerived_quotient_commutative M hDDnorm
  let : IsMulCommutative (K ⧸ A.subgroupOf K) := hcomm
  have hAeq : A = ambientDerivedSubgroup K := by
    dsimp [A, K]
    exact theorem_11_5_secondDerived_subgroupOf_eq_ambientDerived_derived M
  have hNchar : (A.subgroupOf K).Characteristic := by
    rw [hAeq, section15_ambientDerived_subgroupOf_eq]
    infer_instance
  let : (A.subgroupOf K).Characteristic := hNchar
  have hInv : IsInvariant R K (A.subgroupOf K) :=
    isInvariant_of_characteristic (A := R) (G := K) (A.subgroupOf K)
  let : IsInvariant R K (A.subgroupOf K) := hInv
  let : MulDistribMulAction R (K ⧸ A.subgroupOf K) :=
    quotientMulDistribMulAction (A := R) (G := K) (A.subgroupOf K) hInv
  let : MulDistribMulAction R ((K ⧸ A.subgroupOf K) →* ℂˣ) :=
    Section10.characterGroupContragredientMulDistribMulAction R (K ⧸ A.subgroupOf K)
  have hP : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hKcompR : K.IsComplement' R := by
    rcases hP with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, hcompMW1, _hUleD, _hUnil,
        _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
        _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
    have hDnormalInM :
        section10NormalIn (ambientDerivedSubgroup M) M :=
      section12_normalIn_ambientDerivedSubgroup (E := M)
    have hcomp :
        ((ambientDerivedSubgroup M).subgroupOf M).IsComplement'
          (W1.subgroupOf M) :=
      theorem_11_3_complementIn_left_normal_isComplement' hcompMW1 hDnormalInM
    simpa [K, R, section15_ambientDerived_subgroupOf_eq] using hcomp
  have hfamily :
      SHC.card =
        Nat.card
          (Section10.nonidentityOrbitQuotient R ((K ⧸ A.subgroupOf K) →* ℂˣ)) :=
    Section10.inducedKernelFamily_card_eq_nonidentityOrbitQuotient
      hcomm hInv hKcompR hSA
  have h10 := h11.1
  have hfreeQ :
      ∀ a : R, a ≠ 1 →
        ∀ x : K ⧸ A.subgroupOf K, a • x = x → x = 1 := by
    intro a ha x hx
    have hfree0 :=
      Section10.typePDefinitionData_secondDerivedQuotient_fixed_eq_one_of_W1_ne_one_supported
        hP h10 a ha
    dsimp only at hfree0
    exact hfree0 x hx
  have hfreeChar :
      ∀ a : R, a ≠ 1 →
        ∀ χ : (K ⧸ A.subgroupOf K) →* ℂˣ, a • χ = χ → χ = 1 := by
    intro a ha χ hfix
    have hainv : a⁻¹ ≠ 1 := inv_ne_one.mpr ha
    have hχfix : ∀ x : K ⧸ A.subgroupOf K, χ (a⁻¹ • x) = χ x := by
      intro x
      have h := congrFun (congrArg DFunLike.coe hfix) x
      have hact :=
        Section10.characterGroupContragredient_smul_apply
          (A := R) (Q := K ⧸ A.subgroupOf K) a χ x
      exact hact.symm.trans h
    exact Section10.linearCharacter_eq_one_of_fixed_by_fixedPointFree
      a⁻¹ (hfreeQ a⁻¹ hainv) χ hχfix
  have hDleM : ambientDerivedSubgroup M ≤ M :=
    section15_ambientDerived_le
  have hrelInternal : A.relIndex K = u := by
    have hsub := Subgroup.relIndex_subgroupOf
      (H := H ⊔ C) (K := ambientDerivedSubgroup M) (L := M) hDleM
    have hrel :=
      theorem_11_5_relIndex_HC_ambientDerived_eq_card_U_div_card_C
        M MF H U C H0 W1 W2 S τ p q h11
    rw [← hu] at hrel
    change
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).relIndex K = u
    rw [hDD]
    rw [show K = (ambientDerivedSubgroup M).subgroupOf M by
      dsimp [K]
      exact section15_ambientDerived_subgroupOf_eq.symm]
    exact hsub.trans hrel
  have hquotCard : Nat.card (K ⧸ A.subgroupOf K) = u := by
    rw [← Subgroup.index_eq_card]
    simpa [Subgroup.relIndex, hSA.1] using hrelInternal
  have hlinCard : Nat.card ((K ⧸ A.subgroupOf K) →* ℂˣ) = u := by
    let : CommGroup (K ⧸ A.subgroupOf K) := IsMulCommutative.instCommGroup
    let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (K ⧸ A.subgroupOf K)) :=
      complex_hasEnoughRootsOfUnity (Monoid.exponent (K ⧸ A.subgroupOf K))
    rw [← hquotCard]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (K ⧸ A.subgroupOf K) ℂ
  have hW1M : W1 ≤ M :=
    theorem_11_3_W1_le_M_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOdd, _h92⟩
    exact hqW1
  have hRcard : Nat.card R = q := by
    dsimp [R]
    rw [rankThree_card_subgroupOf_eq W1 M hW1M]
    exact hqW1.symm
  have horbit :=
    Section10.nonidentityOrbitQuotient_card_eq_div
      (A := R) (G := (K ⧸ A.subgroupOf K) →* ℂˣ) hfreeChar
  have hcard : SHC.card = (u - 1) / q := by
    rw [hlinCard, hRcard] at horbit
    exact hfamily.trans horbit
  have horbitMul :=
    Section10.nonidentityOrbitQuotient_card_mul_eq_sub_one
      (A := R) (G := (K ⧸ A.subgroupOf K) →* ℂˣ) hfreeChar
  have hmul : SHC.card * q = u - 1 := by
    rw [hlinCard, hRcard, ← hfamily] at horbitMul
    simpa [mul_comm] using horbitMul
  have huPos : 0 < u := by
    rw [← hquotCard]
    exact Nat.card_pos
  exact ⟨hcard, by omega⟩

/-- Complete PF `(11.8.1)` input package, following the source split between
the PF `(9.8)`/`(9.9)` column degree and the Frobenius orbit count. -/
private theorem theorem_11_8_1_characterCountData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hu : u = Nat.card U / Nat.card C) :
    theorem_11_8_1_characterCountData SHC j0 μ q u := by
  rcases theorem_11_8_1_subfamily_count_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ p q u h11 hSHC hu with
    ⟨hcard, hcount⟩
  exact
    ⟨theorem_11_8_1_exists_nonbase_column_degree_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S i0 j0 μ δSign ω σ τ p q u
      h11 hNotation hu,
      hcount, hcard⟩

/-- The PF `(10.9)` residual decomposition used at the start of PF `(11.8.4)`.
Here orthogonality is the contradiction hypothesis of `(11.8)`, so no
comparison between `|W₁|` and `|W₂|` is needed. -/
private theorem theorem_11_8_exists_residual_decomposition_of_orthogonality
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        transformedIrreducibleFamily R σ →
          ζ ∈ S →
          Section1.IsIrreducibleCharacterOnGroup ζ →
            Section1.degree ζ = (Nat.card W1 : ℂ) →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun i : I => σ (ω i j0))) →
                ∃ χ : Section1.ClassFunction G,
                  Section10.theorem_10_9_decompositionData
                      W j0 ω σ τ (Section10.muColumn μ j0) ζ χ ∧
                    Section3.IsSignedIrreducibleCharacter χ := by
  intro h11 hNotation hR hζS hζIrr hζDegree hOrth
  have hSigmaOrth :
      Section10.orthogonalToSigmaIrreducibles W σ
        (Section4Scratch.omegaColumnSigma σ ω j0 -
          τ (Section10.muColumn μ j0 - ζ)) := by
    intro ψ hψ
    have hmem : σ ψ ∈ R := (hR (σ ψ)).2 ⟨ψ, hψ, rfl⟩
    have hzero := hOrth hmem
    have hneg :
        Section4Scratch.omegaColumnSigma σ ω j0 -
            τ (Section10.muColumn μ j0 - ζ) =
          -(τ (Section10.muColumn μ j0 - ζ) -
            Finset.sum Finset.univ (fun i : I => σ (ω i j0))) := by
      unfold Section4Scratch.omegaColumnSigma
      abel
    rw [hneg]
    rw [← neg_one_smul ℂ
      (τ (Section10.muColumn μ j0 - ζ) -
        Finset.sum Finset.univ (fun i : I => σ (ω i j0))),
      Section1.scalarProduct_smul_left, hzero]
    norm_num
  rcases Section10.theorem_10_9_supported_decomposition_of_orthogonal
      h11.1 hNotation rfl hζS hζIrr hζDegree hSigmaOrth with
    ⟨χ, hχ⟩
  have hχself : Section1.scalarProduct G χ χ = 1 := by
    calc
      Section1.scalarProduct G χ χ = (Section5.cfNormSq χ : ℂ) :=
        Section5.scalarProduct_self_eq_cfNormSq χ
      _ = 1 := by rw [hχ.2.2.2]; norm_num
  exact ⟨χ, hχ,
    Section3.signed_irreducible_of_virtual_norm_one_pf39 hχ.2.1 hχself⟩


private theorem theorem_11_8_coherentExtension_image_signed
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    (S1 : Finset (Section1.ClassFunction M))
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (χ : Section1.ClassFunction M) :
    χ ∈ S1 →
      Section1.IsIrreducibleCharacterOnGroup χ →
        Section7.isCoherentExtension S1 τ τ₁ →
          Section3.IsSignedIrreducibleCharacter (τ₁ χ) := by
  intro hχS hχIrr hExt
  have hχSpan : Section5.integerSpan S1 χ :=
    Section5.integerSpan_of_mem S1 hχS
  have hvirt : Theory.Character.IsVirtualCharacter (τ₁ χ) :=
    hExt.2.1 χ hχSpan
  have hself : Section1.scalarProduct G (τ₁ χ) (τ₁ χ) = 1 := by
    calc
      Section1.scalarProduct G (τ₁ χ) (τ₁ χ) =
          Section1.scalarProduct M χ χ := hExt.1 χ χ hχSpan hχSpan
      _ = 1 := Section10.scalarProduct_irreducible_self hχIrr
  exact Section3.signed_irreducible_of_virtual_norm_one_pf39 hvirt hself

private theorem theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SHC : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          Section1.degree ζ = (Nat.card W1 : ℂ) := by
  intro h11 hSHC hζ
  rcases h11 with
    ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  have h11Full :
      hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q := by
    exact ⟨h10, hHMF, htype, hHleD, hUleD, hCeq, hH0H, hH0normM,
      hp, hquot, hchief, hcomm, hpW2, hqW1, hPDef, hOddAnd92⟩
  have hDD : ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C :=
    theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11Full
  have hSHCdd :
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S
        SHC := by
    simpa [hDD] using hSHC
  have hInd : Section6.inducedKernelFamily (derivedSubgroup M)
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M) SHC :=
    theorem_11_5_secondDerived_inducedKernelFamily_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ p q h11Full hSHCdd
  have hnorm :
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).Normal :=
    (theorem_11_5_secondDerived_normalIn_M M).2
  have hcommQuot : IsMulCommutative
      (derivedSubgroup M ⧸
        ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).subgroupOf
          (derivedSubgroup M)) :=
    theorem_11_5_secondDerived_quotient_commutative M hnorm
  have hdegree :
      Section1.degree ζ = ((derivedSubgroup M).relIndex (⊤ : Subgroup M) : ℂ) :=
    Section6.inducedKernelFamily_degree_eq_relIndex_of_quotient_commutative
      hInd hnorm hcommQuot hζ
  have hidx : (derivedSubgroup M).index = Nat.card W1 :=
    Section10.derivedSubgroup_index_eq_card_W1_of_hypothesis_10_1_supported_data h10
  rw [Subgroup.relIndex_top_right] at hdegree
  calc
    Section1.degree ζ = ((derivedSubgroup M).index : ℂ) := hdegree
    _ = (Nat.card W1 : ℂ) := by rw [hidx]

private theorem theorem_11_9_SHC_inducing_character_data_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SHC : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          ∃ θ : Section1.ClassFunction (derivedSubgroup M),
            Section1.IsIrreducibleCharacterOnGroup θ ∧
              Section1.subgroupInKernel' θ
                (((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M).subgroupOf
                  (derivedSubgroup M)) ∧
              θ ≠ Section1.principalCharacter (derivedSubgroup M) ∧
                ζ = Section1.inducedCF (derivedSubgroup M) θ := by
  intro h11 hSHC hζ
  have hDD : ambientDerivedSubgroup (ambientDerivedSubgroup M) = H ⊔ C :=
    theorem_11_5 M MF H U C H0 W1 W2 S τ p q h11
  have hSHCdd :
      section11Subfamily (ambientDerivedSubgroup (ambientDerivedSubgroup M)) S
        SHC := by
    simpa [hDD] using hSHC
  have hInd : Section6.inducedKernelFamily (derivedSubgroup M)
      ((ambientDerivedSubgroup (ambientDerivedSubgroup M)).subgroupOf M) SHC :=
    theorem_11_5_secondDerived_inducedKernelFamily_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ p q h11 hSHCdd
  exact (hInd.2 ζ).mp hζ

private theorem theorem_11_9_SHC_irreducible_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.IsIrreducibleCharacterOnGroup ζ := by
  intro h11 hNotation hSHC hζ
  classical
  have h11Full := h11
  rcases theorem_11_9_SHC_inducing_character_data_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ with
    ⟨θ, hθirr, _hθker, hθne, hζeq⟩
  have hNotationFull :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ :=
    hNotation
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hbook, _hW, _hA0, _h46, _h33,
      _hIso, _hVirt, _hPrincipal, _hσAgreeCyc, _h45, _h48, _hTauA0,
        hFull⟩
  rcases hFull with ⟨σM, xChar, _H_A, _H_A0, hFullData, _hGalois⟩
  rcases hFullData with
    ⟨_h46full, _hW2K, _h31, _hIsoFull, _hVirtFull, _hClassFull,
      _hPrincipalFull, _hA, hSource⟩
  rcases hSource with
    ⟨hω, h43b, _h43c, _h43d, h45a, h45b, _hTauCyc, _hTauA0Full,
      _hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
  have hnotRange : θ ∉ Set.range xChar := by
    intro hθrange
    rcases hθrange with ⟨j, hθj⟩
    have hζ_mu :
        ζ = Section10.muColumn μ j := by
      calc
        ζ = Section1.inducedCF (derivedSubgroup M) (xChar j) := by
          simpa [hθj] using hζeq
        _ = Section10.muColumn μ j := by
          simpa [Section10.muColumn, Section4Scratch.piColumn] using h45a.2.2 j
    by_cases hj : j = j0
    · have hxj0 : xChar j0 = Section1.principalCharacter (derivedSubgroup M) := by
        have hbase :
            μ i0 j0 = Section1.principalCharacter M :=
          (Section4.proposition_4_4_base
            (W1.subgroupOf M) (W2.subgroupOf M) W I J i0 j0 ω σM μ
            (fun j => (δSign j : ℂ)) hω h43b).2
        have hres :
            Section1.subgroupRestriction (derivedSubgroup M) (μ i0 j0) =
              xChar j0 :=
          h45a.1 i0 j0
        rw [hbase] at hres
        ext k
        simpa [Section1.subgroupRestriction, Section1.principalCharacter] using
          (congrFun hres k).symm
      apply hθne
      rw [← hθj, hj, hxj0]
    · rcases theorem_11_8_exists_uniformData_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S i0 j0 μ δSign ω σ τ p q h11Full
        hNotationFull with
        ⟨d, n, δ, hUniform⟩
      rcases theorem_11_3_arithmetic_data_of_hypothesis
          M MF H U C H0 W1 W2 S τ p q h11Full with
        ⟨_hp, hqprime, _hpodd, _hqodd, _hpq⟩
      rcases h11 with
        ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
          _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
      rcases hUniform with
        ⟨_hI, _hJ, _hPrimeW2, hdgt, _hδsign, _hnpos, _hdeg, _hsign, _hdn⟩
      have hUniformFull :
          Section10.uniformMuData W1 W2 j0 μ δSign d n δ := by
        exact ⟨_hI, _hJ, _hPrimeW2, hdgt, _hδsign, _hnpos, _hdeg, _hsign, _hdn⟩
      have hcoldeg :
          Section1.degree (Section10.muColumn μ j) = (d : ℂ) * (Nat.card W1 : ℂ) :=
        theorem_11_8_1_degree_muColumn_of_uniform hUniformFull hj
      have hζdeg :
          Section1.degree ζ = (Nat.card W1 : ℂ) :=
        theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
          M MF H U C H0 W1 W2 S SHC τ ζ p q h11Full hSHC hζ
      have hcast : (Nat.card W1 : ℂ) = (d * Nat.card W1 : ℕ) := by
        calc
          (Nat.card W1 : ℂ) = Section1.degree ζ := hζdeg.symm
          _ = Section1.degree (Section10.muColumn μ j) := by rw [hζ_mu]
          _ = (d : ℂ) * (Nat.card W1 : ℂ) := hcoldeg
          _ = (d * Nat.card W1 : ℕ) := by norm_num [Nat.cast_mul]
      have hnat : Nat.card W1 = d * Nat.card W1 := by
        exact_mod_cast hcast
      have hW1pos : 0 < Nat.card W1 := by
        simpa [hqW1] using hqprime.pos
      have hdone : 1 = d := by
        apply Nat.eq_of_mul_eq_mul_right hW1pos
        simpa using hnat
      omega
  exact hζeq ▸ (h45b.1 θ hθirr hnotRange).1

/-- Every non-base Section 10 column belongs to
`S2 = S(C) \ S(HC)`.  PF `(9.8)` and `(9.9)` identify all reducible members
of the base kernel family with these columns; the kernel condition places
them in `S(C)`, while reducibility excludes `S(HC)`. -/
private theorem theorem_11_8_6_all_nonbase_muColumn_mem_S2_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC SC S2 : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hSC : section11Subfamily C S SC)
    (hS2 : ∀ χ : Section1.ClassFunction M,
      χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC)
    (hu : u = Nat.card U / Nat.card C) :
    ∀ j : J, j ≠ j0 → Section10.muColumn μ j ∈ S2 := by
  classical
  rcases theorem_11_8_1_exists_base_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨SH0, hSH0, hSH0sub⟩
  have hUleD : U ≤ ambientDerivedSubgroup M := by
    rcases h11 with ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hrest⟩
    exact hUleD
  have hCleU : C ≤ U := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, hCeq, _hrest⟩
    rw [hCeq]
    exact inf_le_left
  have hH0leD : H0 ≤ ambientDerivedSubgroup M := hSH0.1
  let SH0C : Finset (Section1.ClassFunction M) :=
    Section9.kernelInducedSubfamily_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0
  have hSH0C :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ C) SH0C :=
    Section9.kernelInducedFamily_subfamily_of_le_sec9
      M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ C) SH0
      (sup_le hH0leD (hCleU.trans hUleD)) le_sup_left hSH0
  have hSH0CsubS : SH0C ⊆ S := by
    intro χ hχ
    exact hSH0sub
      (Section9.kernelInducedSubfamily_subset_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0 hχ)
  have hSH0CsubSC : SH0C ⊆ SC :=
    theorem_11_8_6_kernel_family_subset_SC_of_hypothesis
      M MF H U C H0 W1 W2 S SH0C SC τ p q h11 hSH0C hSH0CsubS hSC
  rcases theorem_11_quotientBarUCardinality_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u0, hBarU0⟩
  have hu0 : u0 = u :=
    (theorem_11_quotientBarUCardinality_eq_card_div U C u0 hBarU0).trans hu.symm
  have hBarU : Section9.quotientBarUCardinality U C u := by
    simpa [hu0] using hBarU0
  have hfinish :
      ∀ (R : Finset (Section1.ClassFunction M)),
        R.card = p - 1 →
          Section9.reducibleCharacterSubfamilyData M SH0 R (q * u) →
            R ⊆ SH0C →
              ∀ j : J, j ≠ j0 → Section10.muColumn μ j ∈ S2 := by
    intro R hRcard hRdata hRsub j hj
    have hmuR : Section10.muColumn μ j ∈ R :=
      theorem_11_8_all_nonbase_muColumn_mem_reducible_family
        M MF H U C H0 W1 W2 W A A0 S SH0 R i0 j0 μ δSign ω σ τ
        p q (q * u) h11 hNotation hSH0sub hRcard hRdata j hj
    apply (hS2 (Section10.muColumn μ j)).mpr
    refine ⟨hSH0CsubSC (hRsub hmuR), ?_⟩
    intro hmuSHC
    exact (hRdata.2.1 (Section10.muColumn μ j) hmuR).1
      (theorem_11_9_SHC_irreducible_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ
        (Section10.muColumn μ j) p q h11 hNotation hSHC hmuSHC)
  rcases theorem_11_case_9_7_split_normalized_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u1, hu1, hsplit⟩
  have hu1u : u1 = u := hu1.trans hu.symm
  rcases hsplit with hcaseA | hcaseB
  · rcases hcaseA with ⟨a, hcaseA, _hpairing⟩
    have hcaseA' :
        Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a := hcaseA
    let Uprime : Subgroup G := (_root_.commutator U).map U.subtype
    let SH0U : Finset (Section1.ClassFunction M) :=
      Section9.kernelInducedSubfamily_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0
    have hUprimeleU : Uprime ≤ U := by
      intro x hx
      rcases hx with ⟨y, _hy, rfl⟩
      exact y.property
    have hSH0U :
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
          (H0 ⊔ Uprime) SH0U :=
      Section9.kernelInducedFamily_subfamily_of_le_sec9
        M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Uprime) SH0
        (sup_le hH0leD (hUprimeleU.trans hUleD)) le_sup_left hSH0
    have h98 := Section9.theorem_9_8
      M MF U W1 W2 H0 C Uprime p q a u SH0 SH0C SH0U
      hcaseA' hBarU rfl hSH0 hSH0C hSH0U
    rcases h98.2 with
      ⟨_hdegreeDiv, _hunderlyingDiv, _hBarU, hreducible, _hlinHC, _hSH0U⟩
    rcases hreducible with ⟨R, hRcard, hRdata, hRsub, _hlinear⟩
    exact hfinish R hRcard hRdata hRsub
  · have hcaseB' :
        Section9.case_9_7_b_data M MF U W1 W2 H0 C p q u := by
      simpa [hu1u] using hcaseB
    let Cprime : Subgroup G := (_root_.commutator C).map C.subtype
    let SH0Cprime : Finset (Section1.ClassFunction M) :=
      Section9.kernelInducedSubfamily_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0
    have hCprimeleC : Cprime ≤ C := by
      intro x hx
      rcases hx with ⟨y, _hy, rfl⟩
      exact y.property
    have hSH0Cprime :
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
          (H0 ⊔ Cprime) SH0Cprime :=
      Section9.kernelInducedFamily_subfamily_of_le_sec9
        M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Cprime) SH0
        (sup_le hH0leD (hCprimeleC.trans (hCleU.trans hUleD)))
        le_sup_left hSH0
    have h99 := Section9.theorem_9_9
      M MF U W1 W2 H0 C Cprime p q u SH0 SH0C SH0Cprime
      hcaseB' rfl hSH0 hSH0C hSH0Cprime
    rcases h99.2 with
      ⟨_hdegreeDiv, _hdegreeInduced, hreducible, _hnoirreducible⟩
    rcases hreducible with ⟨R, hRcard, hRdata, hRsub⟩
    exact hfinish R hRcard hRdata hRsub

/-- PF `(9.11)` makes `S2 = S(C) \ S(HC)` coherent.  The key inclusion is
`S2 ⊆ S(H0 [C,C])`: membership in `S(C)` gives the `C`-kernel condition,
while exclusion from `S(HC)` gives the required nonkernel condition on
`H = MF`. -/
private theorem theorem_11_8_6_coherentFamily_S2_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC SC S2 : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hSC : section11Subfamily C S SC)
    (hS2 : ∀ χ : Section1.ClassFunction M,
      χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC)
    (hu : u = Nat.card U / Nat.card C) :
    Section6.coherentFamily S2 τ := by
  classical
  have h11Full := h11
  rcases h11 with
    ⟨h10, hHMF, _htype, hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
      hp, _hquot, _hchief, _hcomm, hpW2, hqW1, _hPDef, _hOdd, _h92⟩
  rcases theorem_11_8_1_exists_base_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full with
    ⟨SH0, hSH0, hSH0sub⟩
  have hCleU : C ≤ U :=
    (theorem_11_quotientCentralizerIn_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full).1
  have hCleD : C ≤ ambientDerivedSubgroup M := hCleU.trans hUleD
  have hH0leD : H0 ≤ ambientDerivedSubgroup M := hSH0.1
  let Cprime : Subgroup G := (_root_.commutator C).map C.subtype
  have hCprimeleC : Cprime ≤ C := by
    simpa [Cprime] using theorem_11_commutator_map_le C
  let SH0Cprime : Finset (Section1.ClassFunction M) :=
    Section9.kernelInducedSubfamily_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0
  have hSH0Cprime :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ Cprime) SH0Cprime :=
    Section9.kernelInducedFamily_subfamily_of_le_sec9
      M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Cprime) SH0
      (sup_le hH0leD (hCprimeleC.trans hCleD)) le_sup_left hSH0
  have hCM : C ≤ M := hSC.1
  have hHM : H ≤ M := le_sup_left.trans hSHC.1
  have hHsubD :
      H.subgroupOf M ≤ (ambientDerivedSubgroup M).subgroupOf M := by
    intro x hx
    exact Subgroup.mem_subgroupOf.mpr
      (hHleD (Subgroup.mem_subgroupOf.mp hx))
  have hCsubD :
      C.subgroupOf M ≤ (ambientDerivedSubgroup M).subgroupOf M := by
    intro x hx
    exact Subgroup.mem_subgroupOf.mpr
      (hCleD (Subgroup.mem_subgroupOf.mp hx))
  have hHCsubD :
      ((H ⊔ C).subgroupOf M) ≤
        (ambientDerivedSubgroup M).subgroupOf M := by
    intro x hx
    exact Subgroup.mem_subgroupOf.mpr
      ((sup_le hHleD hCleD) (Subgroup.mem_subgroupOf.mp hx))
  have hCnormal : (C.subgroupOf M).Normal :=
    theorem_11_3_C_normal_subgroupOf_M_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  have hHCnormal : ((H ⊔ C).subgroupOf M).Normal :=
    (theorem_11_3_core_normalities_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full).2
  have hDnormal :
      ((ambientDerivedSubgroup M).subgroupOf M).Normal := by
    simpa using
      (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
  let : (C.subgroupOf M).Normal := hCnormal
  let : ((H ⊔ C).subgroupOf M).Normal := hHCnormal
  let : ((ambientDerivedSubgroup M).subgroupOf M).Normal := hDnormal
  have hderived : Section10.derivedInducedFamily M S := by
    rcases h10 with
      ⟨_hMmax, _htype10, hderived, _hW1M, _hW2M, _hW12M, _hDade,
        _h46, _h52⟩
    exact hderived
  have hderivedAmbient : ∀ χ : Section1.ClassFunction M,
      χ ∈ S ↔
        ∃ θ : Section1.ClassFunction
            ((ambientDerivedSubgroup M).subgroupOf M),
          Section1.IsIrreducibleCharacterOnGroup θ ∧
            θ ≠ Section1.principalCharacter
              ((ambientDerivedSubgroup M).subgroupOf M) ∧
            χ = Section1.inducedCF
              ((ambientDerivedSubgroup M).subgroupOf M) θ := by
    intro χ
    rw [section15_ambientDerived_subgroupOf_eq]
    exact hderived χ
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11Full).2.2
  have hS2subPrime : S2 ⊆ SH0Cprime := by
    intro χ hχ
    rcases (hS2 χ).mp hχ with ⟨hχSC, hχnotSHC⟩
    rcases (hSC.2 χ).mp hχSC with ⟨hχS, hχkerC⟩
    rcases (hderivedAmbient χ).mp hχS with
      ⟨θ, hθirr, _hθne, hχeq⟩
    rcases hθirr with ⟨n, ρ, hρirr, hθeq⟩
    subst θ
    have hIndKerC :
        Section1.subgroupInKernel'
          (Section1.inducedCF
            ((ambientDerivedSubgroup M).subgroupOf M) ρ.character)
          (C.subgroupOf M) := by
      rw [← hχeq]
      exact hχkerC
    have hρkerC :
        Section1.subgroupInKernel' ρ.character
          ((C.subgroupOf M).subgroupOf
            ((ambientDerivedSubgroup M).subgroupOf M)) :=
      (Section1.proposition_1_6_a
        ((ambientDerivedSubgroup M).subgroupOf M) (C.subgroupOf M)
        hCsubD ρ).mpr hIndKerC
    apply (hSH0Cprime.2.2 χ).mpr
    refine ⟨ρ.character, ⟨n, ρ, hρirr, rfl⟩, ?_, ?_, hχeq⟩
    · intro hρkerMF
      have hρkerH :
          Section1.subgroupInKernel' ρ.character
            ((H.subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) := by
        simpa [hHMF] using hρkerMF
      have hρkerSup :=
        Section9.subgroupInKernel'_sup_of_irreducible_sec9
          (θ := ρ.character) ⟨n, ρ, hρirr, rfl⟩ hρkerH hρkerC
      have hHCsubEq :
          (((H ⊔ C).subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) =
            ((H.subgroupOf M).subgroupOf
                ((ambientDerivedSubgroup M).subgroupOf M)) ⊔
              ((C.subgroupOf M).subgroupOf
                ((ambientDerivedSubgroup M).subgroupOf M)) := by
        rw [Subgroup.subgroupOf_sup hHM hCM,
          Subgroup.subgroupOf_sup hHsubD hCsubD]
      have hρkerHC :
          Section1.subgroupInKernel' ρ.character
            (((H ⊔ C).subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) := by
        rw [hHCsubEq]
        exact hρkerSup
      have hχkerHC :
          Section1.subgroupInKernel' χ ((H ⊔ C).subgroupOf M) := by
        rw [hχeq]
        exact (Section1.proposition_1_6_a
          ((ambientDerivedSubgroup M).subgroupOf M)
          ((H ⊔ C).subgroupOf M) hHCsubD ρ).mp hρkerHC
      exact hχnotSHC ((hSHC.2 χ).mpr ⟨hχS, hχkerHC⟩)
    · have hCprimeSub :
          ((Cprime.subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) ≤
            ((C.subgroupOf M).subgroupOf
              ((ambientDerivedSubgroup M).subgroupOf M)) := by
        intro x hx
        apply Subgroup.mem_subgroupOf.mpr
        apply hCprimeleC
        exact Subgroup.mem_subgroupOf.mp
          (Subgroup.mem_subgroupOf.mp hx)
      have hρkerCprime :=
        Section9.subgroupInKernel'_mono_sec9 hCprimeSub hρkerC
      simpa [hH0bot] using hρkerCprime
  have hJcard : Nat.card J = Nat.card W2 :=
    Section10.uniformMu_card_J_eq_card_W2_of_hypothesis_10_1_supported_data
      h11Full.1 hNotation
  have hJgt : 1 < Fintype.card J := by
    rw [← Nat.card_eq_fintype_card, hJcard, ← hpW2]
    exact hp.one_lt
  rcases Fintype.exists_ne_of_one_lt_card hJgt j0 with ⟨j, hj⟩
  have hmuS2 : Section10.muColumn μ j ∈ S2 :=
    theorem_11_8_6_all_nonbase_muColumn_mem_S2_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 μ δSign ω σ τ
      p q u h11Full hNotation hSHC hSC hS2 hu j hj
  have hPrimeNonempty : SH0Cprime.Nonempty :=
    ⟨Section10.muColumn μ j, hS2subPrime hmuS2⟩
  have hPrimeSubS : SH0Cprime ⊆ S := by
    intro χ hχ
    apply hSH0sub
    exact Section9.kernelInducedSubfamily_subset_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0 hχ
  have hPrimeClosed : ∀ χ : Section1.ClassFunction M, χ ∈ SH0Cprime →
      Section1.conjugateCharacter χ ∈ SH0Cprime :=
    Section9.kernelInducedFamily_conjugationClosed_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime
      hSH0Cprime
  have h52prime : Section5.hypothesis_5_2_statement SH0Cprime τ :=
    Section5.hypothesis_5_2_statement_subset hPrimeSubS hPrimeNonempty
      hPrimeClosed
      (Section10.hypothesis_5_2_of_hypothesis_10_1_supported_data h11Full.1)
  have hDade : Section9.dadeIsometryRelativeToASet M U τ :=
    theorem_11_dade_ASet_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  have h95 :
      Section9.Hypothesis_9_5 M MF U W1 W2 H0 C Cprime τ SH0 := by
    have h92q : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
      theorem_11_hypothesis_9_2_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11Full
    have h92 :
        Section9.hypothesis_9_2_statement
          M MF U W1 W2 (Nat.card W1) := by
      simpa [hqW1] using h92q
    let hp' : Nat.Primes := ⟨p, hp⟩
    have h94 : Section9.hoReductionData M MF U W2 H0 hp' :=
      theorem_11_hoReductionData_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q hp h11Full
    have hCent : Section9.quotientCentralizerIn MF H0 U C :=
      theorem_11_quotientCentralizerIn_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11Full
    have hBar : ∃ v : ℕ, Section9.quotientBarUCardinality U C v :=
      theorem_11_quotientBarUCardinality_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11Full
    have h52b : Section5.hypothesis_5_2_b_statement SH0 τ :=
      Section5.hypothesis_5_2_b_subset hSH0sub
        (theorem_11_hypothesis_5_2_b_of_hypothesis
          M MF H U C H0 W1 W2 S τ p q h11Full)
    exact ⟨h92, ⟨hp', h94⟩, hCent, hBar, hCprimeleC, rfl, hDade,
      hSH0, h52b⟩
  have hPrimeCoherent : Section6.coherentFamily SH0Cprime τ := by
    simpa [Section9.coherentFamilyForT] using
      (Section9.theorem_9_11 M MF U W1 W2 H0 C Cprime τ SH0 SH0Cprime
        h52prime h95 hSH0Cprime)
  have hSCClosed : ∀ χ : Section1.ClassFunction M, χ ∈ SC →
      Section1.conjugateCharacter χ ∈ SC := by
    intro χ hχ
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 C S SC τ p q h11Full hSC χ hχ
  have hSHCClosed : ∀ χ : Section1.ClassFunction M, χ ∈ SHC →
      Section1.conjugateCharacter χ ∈ SHC := by
    intro χ hχ
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11Full hSHC χ hχ
  have hS2Closed : ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
      Section1.conjugateCharacter χ ∈ S2 := by
    intro χ hχ
    rcases (hS2 χ).mp hχ with ⟨hχSC, hχnotSHC⟩
    apply (hS2 (Section1.conjugateCharacter χ)).mpr
    refine ⟨hSCClosed χ hχSC, ?_⟩
    intro hbarSHC
    apply hχnotSHC
    have hback := hSHCClosed (Section1.conjugateCharacter χ) hbarSHC
    simpa [Section6.theorem_6_6_conjugateCharacter_involutive] using hback
  have hS2Nonempty : S2.Nonempty := ⟨Section10.muColumn μ j, hmuS2⟩
  have h52S2 : Section5.hypothesis_5_2_statement S2 τ :=
    Section5.hypothesis_5_2_statement_subset hS2subPrime hS2Nonempty
      hS2Closed h52prime
  rcases h52S2 with
    ⟨hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
  have hmuBar := h52a ⟨Section10.muColumn μ j, hmuS2⟩
  have hSpanNonempty :
      Section5.integerSpanOnNonempty S2 Section5.puncturedSet :=
    Section5.integerSpanOnNonempty_of_conjugate_pair hmuS2 hmuBar.1
      hmuBar.2 (hsetup.2 ⟨Section10.muColumn μ j, hmuS2⟩)
  exact Section6.coherentFamily_mono hS2subPrime hSpanNonempty hPrimeCoherent

/-- Coherent extensions on disjoint conjugation-stable subfamilies of a
common PF `(5.2)` family have orthogonal images. -/
private theorem theorem_11_8_6_orthogonal_images_of_disjoint_subfamilies
    {L : Type u}
    [Group L]
    [Finite L]
    {G : Type u}
    [Group G]
    [Finite G]
    (S S1 S2 : Finset (Section1.ClassFunction L))
    (T T1 T2 :
      Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hS1sub : S1 ⊆ S)
    (hS2sub : S2 ⊆ S)
    (hS1closed : ∀ χ : Section1.ClassFunction L, χ ∈ S1 →
      Section1.conjugateCharacter χ ∈ S1)
    (hS2closed : ∀ χ : Section1.ClassFunction L, χ ∈ S2 →
      Section1.conjugateCharacter χ ∈ S2)
    (hdisjoint : Disjoint S1 S2)
    (hExt1 : Section7.isCoherentExtension S1 T T1)
    (hExt2 : Section7.isCoherentExtension S2 T T2) :
    Section5.orthogonalFinsets (S1.image T1) (S2.image T2) := by
  classical
  rcases h52 with ⟨hsetup, R, h52a, h52b, h52c, h52d, h52e⟩
  intro φ ψ hφ hψ
  rcases Finset.mem_image.mp hφ with ⟨χ, hχS1, rfl⟩
  rcases Finset.mem_image.mp hψ with ⟨ξ, hξS2, rfl⟩
  let X : S := ⟨χ, hS1sub hχS1⟩
  let Y : S := ⟨ξ, hS2sub hξS2⟩
  have hχbarS1 : Section1.conjugateCharacter χ ∈ S1 :=
    hS1closed χ hχS1
  have hξbarS2 : Section1.conjugateCharacter ξ ∈ S2 :=
    hS2closed ξ hξS2
  have hpairXsub :
      ({(X : Section1.ClassFunction L),
        Section1.conjugateCharacter (X : Section1.ClassFunction L)} :
        Finset (Section1.ClassFunction L)) ⊆ S1 := by
    intro η hη
    simp [X] at hη
    rcases hη with rfl | rfl
    · exact hχS1
    · exact hχbarS1
  have hpairYsub :
      ({(Y : Section1.ClassFunction L),
        Section1.conjugateCharacter (Y : Section1.ClassFunction L)} :
        Finset (Section1.ClassFunction L)) ⊆ S2 := by
    intro η hη
    simp [Y] at hη
    rcases hη with rfl | rfl
    · exact hξS2
    · exact hξbarS2
  have hXiso :=
    Section5.isCFLinearIsometryOnSpan_mono hpairXsub hExt1.1
  have hXvirt :=
    Section5.mapsIntegerSpanToVirtualCharacters_mono hpairXsub hExt1.2.1
  have hYiso :=
    Section5.isCFLinearIsometryOnSpan_mono hpairYsub hExt2.1
  have hYvirt :=
    Section5.mapsIntegerSpanToVirtualCharacters_mono hpairYsub hExt2.2.1
  have hXagree :
      T1 ((X : Section1.ClassFunction L) -
          Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
        T ((X : Section1.ClassFunction L) -
          Section1.conjugateCharacter (X : Section1.ClassFunction L)) := by
    simpa [X] using
      Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
        hExt1 hχS1 hχbarS1
          (Section5.degree_conjugateCharacter_eq_of_isCharacter
            (hsetup.2 X)).symm
  have hYagree :
      T2 ((Y : Section1.ClassFunction L) -
          Section1.conjugateCharacter (Y : Section1.ClassFunction L)) =
        T ((Y : Section1.ClassFunction L) -
          Section1.conjugateCharacter (Y : Section1.ClassFunction L)) := by
    simpa [Y] using
      Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
        hExt2 hξS2 hξbarS2
          (Section5.degree_conjugateCharacter_eq_of_isCharacter
            (hsetup.2 Y)).symm
  have hXsubset :
      Section5.isSubsetSumOf (R X) (T1 χ) := by
    simpa [X] using
      Section5.theorem_5_5 S T R hsetup h52a h52b h52c h52d h52e
        X T1 hXiso hXvirt hXagree
  have hYsubset :
      Section5.isSubsetSumOf (R Y) (T2 ξ) := by
    simpa [Y] using
      Section5.theorem_5_5 S T R hsetup h52a h52b h52c h52d h52e
        Y T2 hYiso hYvirt hYagree
  have hχneξ : χ ≠ ξ := by
    intro hEq
    exact Finset.disjoint_left.mp hdisjoint hχS1 (hEq ▸ hξS2)
  have hXneY : (X : Section1.ClassFunction L) ≠ Y := by
    simpa [X, Y] using hχneξ
  have hχneξbar : χ ≠ Section1.conjugateCharacter ξ := by
    intro hEq
    exact Finset.disjoint_left.mp hdisjoint hχS1 (hEq ▸ hξbarS2)
  have hXneYbar :
      (X : Section1.ClassFunction L) ≠
        Section1.conjugateCharacter (Y : Section1.ClassFunction L) := by
    simpa [X, Y] using hχneξbar
  have hRorth : Section5.orthogonalFinsets (R X) (R Y) :=
    h52e Y X
      (h52c X.2 Y.2 hXneY)
      (h52c X.2 (h52a Y).1 hXneYbar)
  rcases hXsubset with ⟨EX, hEX, hT1⟩
  rcases hYsubset with ⟨EY, hEY, hT2⟩
  have hsumRight : ∀ (E : Finset (Section1.ClassFunction G))
      (f : Section1.ClassFunction G → Section1.ClassFunction G)
      (η : Section1.ClassFunction G),
      Section1.scalarProduct G η (Finset.sum E f) =
        Finset.sum E (fun θ => Section1.scalarProduct G η (f θ)) := by
    intro E
    induction E using Finset.induction_on with
    | empty => simp [Section1.scalarProduct]
    | @insert θ E hθE ih =>
        intro f η
        simp [Finset.sum_insert hθE, Section3.sp_add_right, ih]
  rw [hT1, hT2, Section5.scalarProduct_sum_left_pf58]
  exact Finset.sum_eq_zero (by
    intro η hη
    rw [hsumRight]
    exact Finset.sum_eq_zero (by
      intro θ hθ
      exact hRorth (hEX hη) (hEY hθ)))


private theorem theorem_11_8_6_coherent_union_of_anchor
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    (M : Subgroup G)
    (S SHC SC S2 : Finset (Section1.ClassFunction M))
    (mu : I → J → Section1.ClassFunction M)
    (tau tau1 tau2 :
      Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (j : J)
    (d : ℕ)
    (h52 : Section5.hypothesis_5_2_statement S tau)
    (hS2sub : S2 ⊆ S)
    (hSHCsub : SHC ⊆ S)
    (hS2closed : ∀ chi : Section1.ClassFunction M, chi ∈ S2 →
      Section1.conjugateCharacter chi ∈ S2)
    (hSHCclosed : ∀ chi : Section1.ClassFunction M, chi ∈ SHC →
      Section1.conjugateCharacter chi ∈ SHC)
    (hDisjoint : Disjoint S2 SHC)
    (hExt2 : Section7.isCoherentExtension S2 tau tau2)
    (hExt1 : Section7.isCoherentExtension SHC tau tau1)
    (hCross : Section5.orthogonalFinsets (S2.image tau2) (SHC.image tau1))
    (hmu : Section10.muColumn mu j ∈ S2)
    (hPhiSpan : Section5.integerSpan SHC ((d : ℂ) • zeta))
    (hThetaOn : Section1.supportedOn
      (Section10.muColumn mu j - (d : ℂ) • zeta) Section5.puncturedSet)
    (hAnchor :
      tau (Section10.muColumn mu j - (d : ℂ) • zeta) =
        tau2 (Section10.muColumn mu j) - tau1 ((d : ℂ) • zeta))
    (hSCeq : SC = SHC ∪ S2) :
    Section6.coherentFamily SC tau := by
  rw [hSCeq, Finset.union_comm SHC S2]
  exact Section5.bridgeCoherentExtensions
    S S2 SHC tau tau2 tau1 h52 hS2sub hSHCsub hS2closed hSHCclosed
      hDisjoint hExt2 hExt1 hCross hmu hPhiSpan hThetaOn hAnchor

/-- Evaluating a family at a coefficient basis vector selects that family
member. -/
private theorem theorem_11_8_6_evalCoeff_basisVector
    {L : Type u}
    [Group L]
    {K : Type*}
    [Fintype K]
    [DecidableEq K]
    (f : K → Section1.ClassFunction L)
    (k : K) :
    Section1.evalCoeff f (Section1.basisVector k) = f k := by
  ext g
  rw [Section1.evalCoeff, Finset.sum_eq_single k]
  · simp [Section1.basisVector]
  · intro l _hl hlk
    simp [Section1.basisVector, hlk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- If every member of `S2` is reducible, PF `(4.9)` gives a simultaneous
coherent extension sending every non-base source column to the corresponding
unsigned omega column. -/
private theorem theorem_11_8_6_all_reducible_extension_with_columns_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC SC S2 : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (mu : I → J → Section1.ClassFunction M)
    (deltaSign : J → ℤ)
    (omega : I → J → Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (tau : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u d n : ℕ)
    (delta : ℤ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 mu deltaSign omega sigma tau)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hSC : section11Subfamily C S SC)
    (hS2 : ∀ chi : Section1.ClassFunction M,
      chi ∈ S2 ↔ chi ∈ SC ∧ chi ∉ SHC)
    (hu : u = Nat.card U / Nat.card C)
    (hUniform :
      Section10.uniformMuData W1 W2 j0 mu deltaSign d n delta)
    (hdelta : delta = 1)
    (hAllReducible : ∀ chi : Section1.ClassFunction M, chi ∈ S2 →
      ¬ Section1.IsIrreducibleCharacterOnGroup chi) :
    ∃ tau2 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
      Section7.isCoherentExtension S2 tau tau2 ∧
        ∀ j, j ≠ j0 →
          tau2 (Section10.muColumn mu j) =
            Finset.sum Finset.univ (fun i : I => sigma (omega i j)) := by
  classical
  let : Fintype M := Fintype.ofFinite M
  have hJgt : 1 < Fintype.card J := by
    rw [← Nat.card_eq_fintype_card, hUniform.2.1]
    exact hUniform.2.2.1.one_lt
  rcases Fintype.exists_ne_of_one_lt_card hJgt j0 with ⟨k, hk⟩
  rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
      hNotation with ⟨sigmaM, xChar, H_A, _H_A0, hSupported⟩
  have hSupportedCopy := hSupported
  rcases hSupportedCopy with
    ⟨_h46, _hW2K, _h31, _hSigmaIso, hSigmaVirt, _hSigmaClass,
      _hSigmaPrincipal, _h22A, hSupportedTail⟩
  rcases hSupportedTail with
    ⟨hOmega, h43b, _h43c, _h43d, h45a, h45b, _hTauCyclic,
      _hTauA0, _hTauIso, _hTauPunct, _hTauVirt, _hPF39Column,
      _hPF39Row, _hPF39Conjugate⟩
  have hContext :=
    Section5.theorem_5_3_b_core_context_of_supported_pf53 M hSupported
  rcases hContext with
    ⟨_h46', _hTauCyclic', _hTauA0', _hTauIso', _hTauPunct',
      _hTauVirt', _h52b, _hOmega', _chi, _hChiOrth, _hChiSigned,
      _hChiSigma, _h43b', _h43c', _h43d', _h45a', _h45b', _h47,
      _h48, h49a, h49b, _h410⟩
  have hSign : ∀ j, j ≠ j0 → (deltaSign j : ℂ) = 1 := by
    intro j hj
    rw [hUniform.2.2.2.2.2.2.2.1 j hj, hdelta]
    norm_num
  have hColumnMem : ∀ j, j ≠ j0 → Section10.muColumn mu j ∈ S2 := by
    intro j hj
    exact theorem_11_8_6_all_nonbase_muColumn_mem_S2_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 mu deltaSign
      omega sigma tau p q u h11 hNotation hSHC hSC hS2 hu j hj
  have hColumnDegree : ∀ j, j ≠ j0 →
      Section1.degree (Section10.muColumn mu j) =
        Section1.degree (Section10.muColumn mu k) := by
    intro j hj
    rw [theorem_11_8_1_degree_muColumn_of_uniform hUniform hj,
      theorem_11_8_1_degree_muColumn_of_uniform hUniform hk]
  let T := Section4Scratch.equalDegreeColumnIndex mu j0 k
  let sourceColumn : T → Section1.ClassFunction M :=
    fun t => Section10.muColumn mu t.1
  let targetColumn : T → Section1.ClassFunction G :=
    fun t => Section4Scratch.omegaColumnSigma sigma omega t.1
  have hS2subS : S2 ⊆ S := by
    intro chi hchi
    exact (hSC.2 chi).mp ((hS2 chi).mp hchi).1 |>.1
  have hIndS2 :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) S2 := by
    intro chi hchi
    exact Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data
      h11.1 chi (hS2subS hchi)
  have hClassify : ∀ X : S2, ∃ j : J, j ≠ j0 ∧
      (X : Section1.ClassFunction M) = Section10.muColumn mu j := by
    intro X
    simpa [Section10.muColumn, Section4Scratch.piColumn] using
      (Section5.theorem_5_3_b_nonbase_piColumn_pf53
        hOmega h43b h45a h45b hIndS2 X
          (hAllReducible (X : Section1.ClassFunction M) X.2))
  let columnToS2 : T → S2 := fun t =>
    ⟨sourceColumn t, hColumnMem t.1 t.2.1⟩
  have hColumnToS2Injective : Function.Injective columnToS2 := by
    intro t1 t2 ht
    apply Subtype.ext
    apply Section5.piColumn_injective_pf58 hOmega h43b
    exact congrArg (fun X : S2 => (X : Section1.ClassFunction M)) ht
  have hColumnToS2Surjective : Function.Surjective columnToS2 := by
    intro X
    rcases hClassify X with ⟨j, hj, hX⟩
    let t : T := ⟨j, hj, hColumnDegree j hj⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    exact hX.symm
  let e : T ≃ S2 := Equiv.ofBijective columnToS2
    ⟨hColumnToS2Injective, hColumnToS2Surjective⟩
  have he : ∀ t : T,
      ((e t : S2) : Section1.ClassFunction M) = sourceColumn t := by
    intro t
    rfl
  let P := I × T
  let sourceEntry : P → Section1.ClassFunction M :=
    fun z => mu z.1 z.2.1
  let targetEntry : P → Section1.ClassFunction G :=
    fun z => sigma (omega z.1 z.2.1)
  have hSourceEntryOrth : ∀ z w : P,
      Section1.scalarProduct M (sourceEntry z) (sourceEntry w) =
        if z = w then 1 else 0 := by
    intro z w
    by_cases hzw : z = w
    · subst w
      simp [sourceEntry,
        Section10.scalarProduct_irreducible_self (h43b.2.2.1 z.1 z.2.1)]
    · have hpair : (z.1, z.2.1) ≠ (w.1, w.2.1) := by
        intro hEq
        apply hzw
        apply Prod.ext
        · exact congrArg (fun x : I × J => x.1) hEq
        · apply Subtype.ext
          exact congrArg (fun x : I × J => x.2) hEq
      have hne : sourceEntry z ≠ sourceEntry w := by
        exact h43b.2.2.2.1 (z.1, z.2.1) (w.1, w.2.1) hpair
      simp [hzw, sourceEntry, Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
        (h43b.2.2.1 z.1 z.2.1) (h43b.2.2.1 w.1 w.2.1) hne]
  have hSourceEntryLI : LinearIndependent ℂ sourceEntry := by
    rw [Fintype.linearIndependent_iff]
    intro a ha z
    have hsumFun :
        (∑ w : P, a w • sourceEntry w) =
          (fun g => ∑ w : P, (a w • sourceEntry w) g) := by
      ext g
      simp
    have hinner :
        Section1.scalarProduct M (∑ w : P, a w • sourceEntry w)
            (sourceEntry z) = 0 := by
      rw [ha]
      simp [Section1.scalarProduct]
    have hcoeff :
        Section1.scalarProduct M (∑ w : P, a w • sourceEntry w)
            (sourceEntry z) = a z := by
      rw [hsumFun, Section1.scalarProduct_fintype_sum_left]
      simp_rw [Section1.scalarProduct_smul_left, hSourceEntryOrth]
      simp [mul_ite]
    exact hcoeff ▸ hinner
  let basis := Module.Basis.sumExtend hSourceEntryLI
  have hBasisInl : ∀ z : P, basis (Sum.inl z) = sourceEntry z := by
    intro z
    unfold basis Module.Basis.sumExtend
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  let basisImage :
      P ⊕ Module.Basis.sumExtendIndex hSourceEntryLI →
        Section1.ClassFunction G :=
    fun z => Sum.elim targetEntry (fun _ => 0) z
  let tau2 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G :=
    basis.constr ℂ basisImage
  have hTau2Entry : ∀ z : P, tau2 (sourceEntry z) = targetEntry z := by
    intro z
    calc
      tau2 (sourceEntry z) = tau2 (basis (Sum.inl z)) := by rw [hBasisInl]
      _ = basisImage (Sum.inl z) := basis.constr_basis ℂ basisImage (Sum.inl z)
      _ = targetEntry z := rfl
  have hTau2Column : ∀ t : T, tau2 (sourceColumn t) = targetColumn t := by
    intro t
    rw [show sourceColumn t = ∑ i : I, sourceEntry (i, t) by
      rfl, map_sum]
    change (∑ i : I, tau2 (sourceEntry (i, t))) =
      ∑ i : I, targetEntry (i, t)
    exact Finset.sum_congr rfl (fun i _hi => hTau2Entry (i, t))
  have h49bData := h49b k hk hk
  have hColumnGram : ∀ t s : T,
      Section1.scalarProduct G (targetColumn t) (targetColumn s) =
        Section1.scalarProduct M (sourceColumn t) (sourceColumn s) := by
    intro t s
    have hgram := h49bData.1
      (Section1.basisVector t) (Section1.basisVector s)
    simpa [sourceColumn, targetColumn, hSign k hk,
      theorem_11_8_6_evalCoeff_basisVector, Section10.muColumn,
      Section4Scratch.piColumn] using hgram
  have hLands :=
    Section4Scratch.theorem_4_9_b_lands_in_zIrr
      (derivedSubgroup M) (W1.subgroupOf M) (W2.subgroupOf M) W
      i0 j0 k omega sigmaM sigma mu (fun j => (deltaSign j : ℂ))
      hSigmaVirt hOmega h43b
  have hColumnVirt : ∀ t : T,
      Theory.Character.IsVirtualCharacter (targetColumn t) := by
    intro t
    have hvirt := hLands hk (Section1.basisVector t)
    simpa [targetColumn, hSign k hk,
      theorem_11_8_6_evalCoeff_basisVector] using hvirt
  have hBasisGram : ∀ X Y : S2,
      Section1.scalarProduct G (tau2 X) (tau2 Y) =
        Section1.scalarProduct M X Y := by
    intro X Y
    have hX : (X : Section1.ClassFunction M) = sourceColumn (e.symm X) := by
      simpa using he (e.symm X)
    have hY : (Y : Section1.ClassFunction M) = sourceColumn (e.symm Y) := by
      simpa using he (e.symm Y)
    rw [hX, hY, hTau2Column, hTau2Column]
    exact hColumnGram (e.symm X) (e.symm Y)
  have hBasisVirt : ∀ X : S2,
      Theory.Character.IsVirtualCharacter (tau2 X) := by
    intro X
    have hX : (X : Section1.ClassFunction M) = sourceColumn (e.symm X) := by
      simpa using he (e.symm X)
    rw [hX, hTau2Column]
    exact hColumnVirt (e.symm X)
  have hAgreement :
      Section5.agreesOnIntegerSpanOn S2 Section5.puncturedSet tau tau2 := by
    intro phi hphi
    rcases hphi with ⟨⟨v, rfl⟩, hPunct⟩
    let w : Section1.CoeffVector T := fun t => v (e t)
    have hSourceEval :
        Section1.evalCoeff sourceColumn w =
          Section1.evalCoeff
            (fun X : S2 => (X : Section1.ClassFunction M)) v := by
      rw [Section1.evalCoeff, Section1.evalCoeff]
      exact Fintype.sum_equiv e
        (fun t : T => (w t : ℂ) • sourceColumn t)
        (fun X : S2 => (v X : ℂ) • (X : Section1.ClassFunction M))
        (by intro t; simp [w, he t])
    have hSourcePunct :
        Section1.supportedOn (Section1.evalCoeff sourceColumn w)
          Section5.puncturedSet := by
      rw [hSourceEval]
      exact hPunct
    have hA : Section1.supportedOn (Section1.evalCoeff sourceColumn w) A :=
      ((h49a k hk hk).2.2 w).mp hSourcePunct
    have hTauAgreement :
        tau (Section1.evalCoeff sourceColumn w) =
          Section1.evalCoeff targetColumn w := by
      simpa [sourceColumn, targetColumn, hSign k hk, Section10.muColumn,
        Section4Scratch.piColumn] using
        h49bData.2 w hA
    calc
      tau2 (Section1.evalCoeff
          (fun X : S2 => (X : Section1.ClassFunction M)) v) =
          tau2 (Section1.evalCoeff sourceColumn w) := by rw [hSourceEval]
      _ = Section1.evalCoeff targetColumn w := by
        rw [Section5.map_evalCoeff]
        exact congrArg (fun f => Section1.evalCoeff f w)
          (funext hTau2Column)
      _ = tau (Section1.evalCoeff sourceColumn w) := hTauAgreement.symm
      _ = tau (Section1.evalCoeff
          (fun X : S2 => (X : Section1.ClassFunction M)) v) := by
        rw [hSourceEval]
  have hExt : Section7.isCoherentExtension S2 tau tau2 := by
    refine ⟨?_, ?_, hAgreement⟩
    · intro phi psi hphi hpsi
      rcases hphi with ⟨v, rfl⟩
      rcases hpsi with ⟨w, rfl⟩
      rw [Section5.map_evalCoeff, Section5.map_evalCoeff]
      exact Section5.scalarProduct_evalCoeff_eq_of_gram_eq
        (fun X : S2 => (X : Section1.ClassFunction M))
        (fun X : S2 => tau2 (X : Section1.ClassFunction M))
        hBasisGram v w
    · intro phi hphi
      rcases hphi with ⟨v, rfl⟩
      rw [Section5.map_evalCoeff]
      exact Section5.isVirtualCharacter_evalCoeff_pf56
        (fun X : S2 => tau2 (X : Section1.ClassFunction M))
        hBasisVirt v
  refine ⟨tau2, hExt, ?_⟩
  intro j hj
  let t : T := ⟨j, hj, hColumnDegree j hj⟩
  simpa [sourceColumn, targetColumn, Section4Scratch.omegaColumnSigma] using
    hTau2Column t

/-- In the irreducible branch of PF `(11.8.6)`, PF `(5.3.b)` makes the
coherent image of the chosen irreducible member of `S2` orthogonal to every
transformed table entry. -/
private theorem theorem_11_8_6_irreducible_coherent_image_sigma_omega_orthogonal
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S S2 : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (mu : I → J → Section1.ClassFunction M)
    (deltaSign : J → ℤ)
    (omega : I → J → Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (tau tau2 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (xi : Section1.ClassFunction M)
    (p q : ℕ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 mu deltaSign omega sigma tau)
    (hS2sub : S2 ⊆ S)
    (hS2closed : ∀ chi : Section1.ClassFunction M, chi ∈ S2 →
      Section1.conjugateCharacter chi ∈ S2)
    (hxi : xi ∈ S2)
    (hxiIrr : Section1.IsIrreducibleCharacterOnGroup xi)
    (hExt : Section7.isCoherentExtension S2 tau tau2) :
    ∀ i j, Section1.scalarProduct G (tau2 xi) (sigma (omega i j)) = 0 := by
  intro i j
  classical
  let : Fintype M := Fintype.ofFinite M
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with
    ⟨sigmaM, xChar, _H_A, _H_A0, hSupported⟩
  have h52a : Section5.hypothesis_5_2_a_statement S2 :=
    Section5.hypothesis_5_2_a_subset hS2sub hS2closed
      (Section10.hypothesis_5_2_a_of_hypothesis_10_1_supported_data h11.1)
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) S2 := by
    intro chi hchi
    exact Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data
      h11.1 chi (hS2sub hchi)
  have hRpack :=
    Section5.theorem_5_3_b_core
      (K := derivedSubgroup M)
      (W1 := W1.subgroupOf M)
      (W2 := W2.subgroupOf M)
      (W := W)
      (H := derivedSubgroup M)
      (A := A)
      (i0 := i0)
      (j0 := j0)
      (ω := omega)
      (σL := sigmaM)
      (σ := sigma)
      (piChar := mu)
      (xChar := xChar)
      (deltaSign := fun j => (deltaSign j : ℂ))
      (τ := tau)
      (S := S2)
      (Section5.theorem_5_3_b_core_context_of_supported_pf53 M hSupported)
      ⟨xi, hxi⟩ h52a hInd
  rcases hRpack with
    ⟨R53, hsetup, h52a53, h52b, h52c, h52d, h52e, hExtra⟩
  let X : S2 := ⟨xi, hxi⟩
  have hxiBar : Section1.conjugateCharacter xi ∈ S2 := hS2closed xi hxi
  have hpairSubset :
      ({(X : Section1.ClassFunction M),
        Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
        Finset (Section1.ClassFunction M)) ⊆ S2 := by
    intro chi hchi
    simp [X] at hchi
    rcases hchi with rfl | rfl
    · exact hxi
    · exact hxiBar
  have hpairIso :=
    Section5.isCFLinearIsometryOnSpan_mono hpairSubset hExt.1
  have hpairVirt :=
    Section5.mapsIntegerSpanToVirtualCharacters_mono hpairSubset hExt.2.1
  have hdiffOn :
      Section5.integerSpanOn S2 Section5.puncturedSet
        ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) := by
    refine ⟨Section5.integerSpan_sub (Section5.integerSpan_of_mem S2 hxi)
      (Section5.integerSpan_of_mem S2 hxiBar), ?_⟩
    apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
    change Section1.degree xi -
      Section1.degree (Section1.conjugateCharacter xi) = 0
    rw [Section5.degree_conjugateCharacter_eq_of_isCharacter (hsetup.2 X)]
    ring
  have hagree :
      tau2 ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) =
        tau ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) :=
    hExt.2.2 _ hdiffOn
  have hsubset : Section5.isSubsetSumOf (R53 X) (tau2 xi) := by
    have hsubsetX := Section5.theorem_5_5 S2 tau R53 hsetup h52a53 h52b
      h52c h52d h52e X tau2 hpairIso hpairVirt hagree
    simpa [X] using hsubsetX
  have homega :
      sigma (omega i j) ∈
        (Finset.univ.image fun z : I × J => sigma (omega z.1 z.2)) :=
    Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩
  exact Section10.scalarProduct_subsetSum_left_eq_zero_of_orthogonalFinsets
    hsubset (hExtra X hxiIrr) homega


private theorem theorem_11_8_6_exists_extension_with_columns_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC SC S2 : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (mu : I → J → Section1.ClassFunction M)
    (deltaSign : J → ℤ)
    (omega : I → J → Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (tau tau1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (p q u d n : ℕ)
    (delta : ℤ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 mu deltaSign omega sigma tau)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hSC : section11Subfamily C S SC)
    (hS2 : ∀ chi : Section1.ClassFunction M,
      chi ∈ S2 ↔ chi ∈ SC ∧ chi ∉ SHC)
    (hu : u = Nat.card U / Nat.card C)
    (hUniform :
      Section10.uniformMuData W1 W2 j0 mu deltaSign d n delta)
    (hdelta : delta = 1)
    (hzeta : zeta ∈ SHC)
    (hExt1 : Section7.isCoherentExtension SHC tau tau1)
    (hTheta : ∀ j, j ≠ j0 →
      tau (Section10.muColumn mu j - (d : ℂ) • zeta) =
        Section4Scratch.omegaColumnSigma sigma omega j -
          (d : ℂ) • tau1 zeta) :
    ∃ tau2 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
      Section7.isCoherentExtension S2 tau tau2 ∧
        ∀ j, j ≠ j0 →
          tau2 (Section10.muColumn mu j) =
            Finset.sum Finset.univ (fun i : I => sigma (omega i j)) := by
  classical
  let : Fintype M := Fintype.ofFinite M
  by_cases hAllReducible : ∀ chi : Section1.ClassFunction M, chi ∈ S2 →
      ¬ Section1.IsIrreducibleCharacterOnGroup chi
  · exact theorem_11_8_6_all_reducible_extension_with_columns_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 mu deltaSign
      omega sigma tau p q u d n delta h11 hNotation hSHC hSC hS2 hu
      hUniform hdelta hAllReducible
  have hIrrExists : ∃ xi : Section1.ClassFunction M,
      xi ∈ S2 ∧ Section1.IsIrreducibleCharacterOnGroup xi := by
    by_contra hnone
    apply hAllReducible
    intro chi hchi hchiIrr
    apply hnone
    exact ⟨chi, hchi, hchiIrr⟩
  rcases hIrrExists with ⟨xi, hxi, hxiIrr⟩
  have hCohS2 : Section6.coherentFamily S2 tau :=
    theorem_11_8_6_coherentFamily_S2_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 mu deltaSign
      omega sigma tau p q u h11 hNotation hSHC hSC hS2 hu
  unfold Section6.coherentFamily Section5.definition_5_1_statement
    Section5.IsCoherentTriple at hCohS2
  rcases hCohS2 with
    ⟨_hSource, _hNonempty, tau2, hIso2, hVirt2, hAgree2⟩
  have hExt2 : Section7.isCoherentExtension S2 tau tau2 :=
    ⟨hIso2, hVirt2, hAgree2⟩
  have hSHCsub : SHC ⊆ S := theorem_11_8_SHC_subset_S hSHC
  have hS2sub : S2 ⊆ S := by
    intro chi hchi
    exact (hSC.2 chi).mp ((hS2 chi).mp hchi).1 |>.1
  have hSHCclosed : ∀ chi : Section1.ClassFunction M, chi ∈ SHC →
      Section1.conjugateCharacter chi ∈ SHC := by
    intro chi hchi
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC tau p q h11 hSHC chi hchi
  have hSCclosed : ∀ chi : Section1.ClassFunction M, chi ∈ SC →
      Section1.conjugateCharacter chi ∈ SC := by
    intro chi hchi
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 C S SC tau p q h11 hSC chi hchi
  have hS2closed : ∀ chi : Section1.ClassFunction M, chi ∈ S2 →
      Section1.conjugateCharacter chi ∈ S2 := by
    intro chi hchi
    rcases (hS2 chi).mp hchi with ⟨hchiSC, hchiNotSHC⟩
    apply (hS2 (Section1.conjugateCharacter chi)).mpr
    refine ⟨hSCclosed chi hchiSC, ?_⟩
    intro hbarSHC
    apply hchiNotSHC
    have hback := hSHCclosed (Section1.conjugateCharacter chi) hbarSHC
    simpa [Section6.theorem_6_6_conjugateCharacter_involutive] using hback
  have hDisjoint : Disjoint SHC S2 := by
    rw [Finset.disjoint_left]
    intro chi hchiSHC hchiS2
    exact ((hS2 chi).mp hchiS2).2 hchiSHC
  have h52Full : Section5.hypothesis_5_2_statement S tau :=
    Section10.hypothesis_5_2_of_hypothesis_10_1_supported_data h11.1
  have h52Data := h52Full
  rcases h52Data with
    ⟨_hSetup, _R, h52aFull, h52bFull, h52cFull, _h52d, _h52e⟩
  have h52aS2 : Section5.hypothesis_5_2_a_statement S2 :=
    Section5.hypothesis_5_2_a_subset hS2sub hS2closed h52aFull
  have hIndS2 :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) S2 := by
    intro chi hchi
    exact Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data
      h11.1 chi (hS2sub hchi)
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with
    ⟨sigmaM, xChar, _H_A, _H_A0, hSupported⟩
  have hContext :=
    Section5.theorem_5_3_b_core_context_of_supported_pf53 M hSupported
  have hCross :
      Section5.orthogonalFinsets (SHC.image tau1) (S2.image tau2) :=
    theorem_11_8_6_orthogonal_images_of_disjoint_subfamilies
      S SHC S2 tau tau1 tau2 h52Full hSHCsub hS2sub hSHCclosed hS2closed
      hDisjoint hExt1 hExt2
  have hCrossPoint : ∀ chi, chi ∈ SHC → ∀ psi, psi ∈ S2 →
      Section1.scalarProduct G (tau1 chi) (tau2 psi) = 0 := by
    intro chi hchi psi hpsi
    exact hCross
      (Finset.mem_image.mpr ⟨chi, hchi, rfl⟩)
      (Finset.mem_image.mpr ⟨psi, hpsi, rfl⟩)
  have hXiSigma : ∀ i j,
      Section1.scalarProduct G (tau2 xi) (sigma (omega i j)) = 0 :=
    theorem_11_8_6_irreducible_coherent_image_sigma_omega_orthogonal
      M MF H U C H0 W1 W2 W A A0 S S2 i0 j0 mu deltaSign omega sigma
      tau tau2 xi p q h11 hNotation hS2sub hS2closed hxi hxiIrr hExt2
  have hSign : ∀ j, j ≠ j0 → (deltaSign j : ℂ) = 1 := by
    intro j hj
    rw [hUniform.2.2.2.2.2.2.2.1 j hj, hdelta]
    norm_num
  have h11Fields := h11
  rcases h11Fields with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H,
      _hH0normal, _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1,
      _hPDef, _hOdd, _h92⟩
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S tau p q h11 with
    ⟨_hpPrime, hqPrime, _hpOdd, _hqOdd, _hpq⟩
  have hcardI : Fintype.card I = q := by
    rw [← Nat.card_eq_fintype_card, hUniform.1, ← hqW1]
  have hcardINeZero : Fintype.card I ≠ 0 := by
    rw [hcardI]
    exact hqPrime.ne_zero
  have hcardINeOne : Fintype.card I ≠ 1 := by
    rw [hcardI]
    exact hqPrime.ne_one
  have hcardICNeZero : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast hcardINeZero
  have hMuNotIrr : ∀ j, j ≠ j0 →
      ¬ Section1.IsIrreducibleCharacterOnGroup (Section10.muColumn mu j) := by
    intro j _hj hMuIrr
    have hselfOne := Section10.scalarProduct_irreducible_self hMuIrr
    have hselfCard :
        Section1.scalarProduct M (Section10.muColumn mu j)
            (Section10.muColumn mu j) = (Fintype.card I : ℂ) := by
      simpa using
        Section10.theorem_10_10_4_muColumn_gram_supported hNotation j j
    have hcast : (Fintype.card I : ℂ) = 1 := hselfCard.symm.trans hselfOne
    apply hcardINeOne
    exact_mod_cast hcast
  have hzetaDegree : Section1.degree zeta = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC tau zeta p q h11 hSHC hzeta
  have hxiIrrCopy := hxiIrr
  rcases hxiIrrCopy with ⟨e, rho, hrhoIrr, hxiEq⟩
  have hxiIrr' : Section1.IsIrreducibleCharacterOnGroup xi :=
    ⟨e, rho, hrhoIrr, hxiEq⟩
  have hxiDegree : Section1.degree xi = (e : ℂ) := by
    rw [hxiEq, Section1.degree_representation_character]
    simp
  have heNeZero : (e : ℂ) ≠ 0 := by
    intro he
    apply Section3.degree_ne_zero_of_isIrreducibleCharacterOnGroup xi hxiIrr'
    rw [hxiDegree, he]
  refine ⟨tau2, hExt2, ?_⟩
  intro k hk
  have hMuMem : Section10.muColumn mu k ∈ S2 :=
    theorem_11_8_6_all_nonbase_muColumn_mem_S2_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 mu deltaSign
      omega sigma tau p q u h11 hNotation hSHC hSC hS2 hu k hk
  rcases Section10.exists_conjugate_muColumn_index_of_section10FourSixNotationSupportedData
      hNotation hk with
    ⟨j, hj, hConjColumn, hConjNe⟩
  have hConjPi :
      Section1.conjugateCharacter (Section4Scratch.piColumn mu k) =
        Section4Scratch.piColumn mu j := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using hConjColumn
  have hMuPi : Section4Scratch.piColumn mu k ∈ S2 := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using hMuMem
  have h58 :=
    Section5.theorem_5_8_core
      (K := derivedSubgroup M)
      (W1 := W1.subgroupOf M)
      (W2 := W2.subgroupOf M)
      (W := W)
      (H := derivedSubgroup M)
      (A := A)
      (i0 := i0)
      (j0 := j0)
      (ω := omega)
      (σL := sigmaM)
      (σ := sigma)
      (piChar := mu)
      (xChar := xChar)
      (deltaSign := fun j => (deltaSign j : ℂ))
      (τ := tau)
      (S := S2)
      hContext h52aS2 ⟨⟨xi, hxi⟩, hxiIrr⟩ hIndS2
      k hk hMuPi j hConjPi tau2 hExt2.1 hExt2.2.1 hExt2.2.2
  rcases h58 with hGood | hBad
  · simpa [Section10.muColumn, Section4Scratch.piColumn,
      Section4Scratch.omegaColumnSigma, hSign k hk] using hGood
  · exfalso
    let muK : Section1.ClassFunction M := Section10.muColumn mu k
    let targetK : Section1.ClassFunction G :=
      Section4Scratch.omegaColumnSigma sigma omega k
    let targetJ : Section1.ClassFunction G :=
      Section4Scratch.omegaColumnSigma sigma omega j
    let D : ℕ := d * Nat.card W1
    let gamma : Section1.ClassFunction M :=
      (e : ℂ) • muK - (D : ℂ) • xi
    let theta : Section1.ClassFunction M := muK - (d : ℂ) • zeta
    have hjk : j ≠ k := by
      intro hjk
      subst j
      exact hConjNe rfl
    have hMuDegree : Section1.degree muK = (D : ℂ) := by
      simpa [muK, D, Nat.cast_mul] using
        (theorem_11_8_1_degree_muColumn_of_uniform hUniform hk)
    have hMuSelf : Section1.scalarProduct M muK muK =
        (Fintype.card I : ℂ) := by
      simpa [muK] using
        Section10.theorem_10_10_4_muColumn_gram_supported hNotation k k
    have hXiNeMu : xi ≠ muK := by
      intro hEq
      apply hMuNotIrr k hk
      have hEq' : xi = Section10.muColumn mu k := by
        simpa [muK] using hEq
      exact hEq' ▸ hxiIrr
    have hXiMu : Section1.scalarProduct M xi muK = 0 :=
      h52cFull (hS2sub hxi) (hS2sub hMuMem) hXiNeMu
    have hMuNeZeta : muK ≠ zeta := by
      intro hEq
      apply ((hS2 (Section10.muColumn mu k)).mp hMuMem).2
      rw [show Section10.muColumn mu k = zeta by simpa [muK] using hEq]
      exact hzeta
    have hXiNeZeta : xi ≠ zeta := by
      intro hEq
      exact ((hS2 xi).mp hxi).2 (hEq ▸ hzeta)
    have hMuZeta : Section1.scalarProduct M muK zeta = 0 :=
      h52cFull (hS2sub hMuMem) (hSHCsub hzeta) hMuNeZeta
    have hXiZeta : Section1.scalarProduct M xi zeta = 0 :=
      h52cFull (hS2sub hxi) (hSHCsub hzeta) hXiNeZeta
    have hGammaOnS2 :
        Section5.integerSpanOn S2 Section5.puncturedSet gamma := by
      refine ⟨?_, ?_⟩
      · exact Section5.integerSpan_sub
          (Section5.integerSpan_zsmul (e : ℤ)
            (Section5.integerSpan_of_mem S2 hMuMem))
          (Section5.integerSpan_zsmul (D : ℤ)
            (Section5.integerSpan_of_mem S2 hxi))
      · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
        change (e : ℂ) * Section1.degree muK -
          (D : ℂ) * Section1.degree xi = 0
        rw [hMuDegree, hxiDegree]
        ring
    have hGammaOnS :
        Section5.integerSpanOn S Section5.puncturedSet gamma :=
      ⟨Section5.integerSpan_mono hS2sub hGammaOnS2.1, hGammaOnS2.2⟩
    have hThetaOnS :
        Section5.integerSpanOn S Section5.puncturedSet theta := by
      refine ⟨?_, ?_⟩
      · exact Section5.integerSpan_sub
          (Section5.integerSpan_of_mem S (hS2sub hMuMem))
          (Section5.integerSpan_zsmul (d : ℤ)
            (Section5.integerSpan_of_mem S (hSHCsub hzeta)))
      · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
        change Section1.degree muK - (d : ℂ) * Section1.degree zeta = 0
        rw [hMuDegree, hzetaDegree]
        simp [D, Nat.cast_mul]
    have hSourcePair :
        Section1.scalarProduct M gamma theta =
          (e : ℂ) * (Fintype.card I : ℂ) := by
      simp only [gamma, theta, Section5.scalarProduct_sub_left_pf53,
        Section5.scalarProduct_sub_right_pf53, Section1.scalarProduct_smul_left,
        Section1.scalarProduct_smul_right, hMuSelf, hMuZeta, hXiMu,
        hXiZeta]
      simp
    have hTauPair :
        Section1.scalarProduct G (tau2 gamma) (tau theta) =
          Section1.scalarProduct M gamma theta := by
      rw [hExt2.2.2 gamma hGammaOnS2]
      exact h52bFull.1 gamma theta hGammaOnS hThetaOnS
    have hTauPairNe :
        Section1.scalarProduct G (tau2 gamma) (tau theta) ≠ 0 := by
      rw [hTauPair, hSourcePair]
      exact mul_ne_zero heNeZero hcardICNeZero
    have hTau2MuBad : tau2 muK = (-1 : ℂ) • targetJ := by
      simpa [muK, targetJ, Section10.muColumn, Section4Scratch.piColumn,
        hSign k hk] using hBad.1
    have hMuTarget :
        Section1.scalarProduct G (tau2 muK) targetK = 0 := by
      rw [hTau2MuBad, Section1.scalarProduct_smul_left]
      rw [show Section1.scalarProduct G targetJ targetK = 0 by
        simpa [targetJ, targetK, hjk] using
          Section10.theorem_10_10_4_omegaColumnSigma_gram_supported
            hNotation j k]
      simp
    have hXiTarget :
        Section1.scalarProduct G (tau2 xi) targetK = 0 := by
      have hTargetFun : targetK = fun g =>
          ∑ i : I, sigma (omega i k) g := by
        ext g
        simp [targetK, Section4Scratch.omegaColumnSigma]
      rw [hTargetFun, Section1.scalarProduct_fintype_sum_right]
      exact Finset.sum_eq_zero (by intro i _hi; exact hXiSigma i k)
    have hMuTau1 :
        Section1.scalarProduct G (tau2 muK) (tau1 zeta) = 0 := by
      have hForward := hCrossPoint zeta hzeta (Section10.muColumn mu k) hMuMem
      have hstar := Section1.scalarProduct_star_swap
        (G := G) (tau2 muK) (tau1 zeta)
      simpa [muK, hForward] using hstar.symm
    have hXiTau1 :
        Section1.scalarProduct G (tau2 xi) (tau1 zeta) = 0 := by
      have hForward := hCrossPoint zeta hzeta xi hxi
      have hstar := Section1.scalarProduct_star_swap
        (G := G) (tau2 xi) (tau1 zeta)
      simpa [hForward] using hstar.symm
    have hZero : Section1.scalarProduct G (tau2 gamma) (tau theta) = 0 := by
      rw [show tau theta = targetK - (d : ℂ) • tau1 zeta by
        simpa [theta, muK, targetK] using hTheta k hk]
      simp only [gamma, map_sub, map_smul,
        Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
        Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_right,
        hMuTarget, hMuTau1, hXiTarget, hXiTau1]
      simp
    exact hTauPairNe hZero


private theorem theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ξ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ξ ∈ SHC →
            Section7.isCoherentExtension SHC τ τ₁ →
              ∀ i j,
                Section1.scalarProduct G (τ₁ ξ) (σ (ω i j)) = 0 := by
  intro h11 hNotation hSHC hξ hExt i j
  classical
  let : Fintype M := Fintype.ofFinite M
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with ⟨σM, xChar, H_A, _H_A0, hSupported⟩
  have hsub : SHC ⊆ S := theorem_11_8_SHC_subset_S hSHC
  have hclosed : ∀ χ : Section1.ClassFunction M, χ ∈ SHC →
      Section1.conjugateCharacter χ ∈ SHC := by
    intro χ hχ
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC χ hχ
  have h52a : Section5.hypothesis_5_2_a_statement SHC :=
    Section5.hypothesis_5_2_a_subset hsub hclosed
      (Section10.hypothesis_5_2_a_of_hypothesis_10_1_supported_data h11.1)
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) SHC := by
    intro χ hχ
    exact Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data
      h11.1 χ (hsub hχ)
  have hξIrr : Section1.IsIrreducibleCharacterOnGroup ξ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotation hSHC hξ
  have hRpack :=
    Section5.theorem_5_3_b_core
      (K := derivedSubgroup M)
      (W1 := W1.subgroupOf M)
      (W2 := W2.subgroupOf M)
      (W := W)
      (H := derivedSubgroup M)
      (A := A)
      (i0 := i0)
      (j0 := j0)
      (ω := ω)
      (σL := σM)
      (σ := σ)
      (piChar := μ)
      (xChar := xChar)
      (deltaSign := fun j => (δSign j : ℂ))
      (τ := τ)
      (S := SHC)
      (Section5.theorem_5_3_b_core_context_of_supported_pf53 M hSupported)
      ⟨ξ, hξ⟩ h52a hInd
  rcases hRpack with
    ⟨R53, hsetup, h52a53, h52b, h52c, h52d, h52e, hExtra⟩
  let X : SHC := ⟨ξ, hξ⟩
  have hξbar : Section1.conjugateCharacter ξ ∈ SHC := hclosed ξ hξ
  have hpairSubset :
      ({(X : Section1.ClassFunction M),
        Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
        Finset (Section1.ClassFunction M)) ⊆ SHC := by
    intro χ hχ
    simp [X] at hχ
    rcases hχ with rfl | rfl
    · exact hξ
    · exact hξbar
  have hpairIso :
      Section5.isCFLinearIsometryOnSpan
        ({(X : Section1.ClassFunction M),
          Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
          Finset (Section1.ClassFunction M)) τ₁ :=
    Section5.isCFLinearIsometryOnSpan_mono hpairSubset hExt.1
  have hpairVirt :
      Section5.mapsIntegerSpanToVirtualCharacters
        ({(X : Section1.ClassFunction M),
          Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
          Finset (Section1.ClassFunction M)) τ₁ :=
    Section5.mapsIntegerSpanToVirtualCharacters_mono hpairSubset hExt.2.1
  have hdiffOn :
      Section5.integerSpanOn SHC Section5.puncturedSet
        ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) := by
    refine ⟨Section5.integerSpan_sub (Section5.integerSpan_of_mem SHC hξ)
      (Section5.integerSpan_of_mem SHC hξbar), ?_⟩
    apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
    change Section1.degree ξ -
      Section1.degree (Section1.conjugateCharacter ξ) = 0
    rw [Section5.degree_conjugateCharacter_eq_of_isCharacter (hsetup.2 X)]
    ring
  have hagree :
      τ₁ ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) =
        τ ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) :=
    hExt.2.2 _ hdiffOn
  have hsubset : Section5.isSubsetSumOf (R53 X) (τ₁ ξ) := by
    have hsubsetX := Section5.theorem_5_5 SHC τ R53 hsetup h52a53 h52b
      h52c h52d h52e X τ₁ hpairIso hpairVirt hagree
    simpa [X] using hsubsetX
  have homega :
      σ (ω i j) ∈
        (Finset.univ.image fun p : I × J => σ (ω p.1 p.2)) :=
    Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩
  exact Section10.scalarProduct_subsetSum_left_eq_zero_of_orthogonalFinsets
    hsubset (hExtra X hξIrr) homega

/-- The base column is orthogonal to every member of `S(HC)`. -/
public theorem theorem_11_8_muColumn_SHC_scalarProduct_eq_zero_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ξ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ξ ∈ SHC →
            Section1.scalarProduct M (Section10.muColumn μ j0) ξ = 0 := by
  intro h11 hNotation hSHC hξ
  classical
  have hμirr : ∀ i j, Section1.IsIrreducibleCharacterOnGroup (μ i j) :=
    Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData hNotation
  have hξIrr : Section1.IsIrreducibleCharacterOnGroup ξ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotation hSHC hξ
  have hξDegree : Section1.degree ξ = (q : ℂ) := by
    have hξDegreeW1 := theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ξ p q h11 hSHC hξ
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    rw [hξDegreeW1, hqW1]
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨_hp, hqprime, _hpodd, _hqodd, _hpq⟩
  have hentry : ∀ i : I, Section1.scalarProduct M (μ i j0) ξ = 0 := by
    intro i
    have hμDegree : Section1.degree (μ i j0) = (1 : ℂ) :=
      Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
        hNotation i
    have hne : μ i j0 ≠ ξ := by
      intro hEq
      have hdeg := congrArg Section1.degree hEq
      rw [hμDegree, hξDegree] at hdeg
      have hqone : q = 1 := by exact_mod_cast hdeg.symm
      exact hqprime.ne_one hqone
    exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hμirr i j0) hξIrr hne
  rw [Section10.muColumn]
  have hsum_fun :
      (∑ i : I, μ i j0) = fun x => ∑ i : I, μ i j0 x := by
    ext x
    simp
  rw [hsum_fun, Section1.scalarProduct_fintype_sum_left]
  simp [hentry]


private theorem theorem_11_8_tau_SHC_gap_muColumn_gap_scalarProduct_eq_neg_one
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ ξ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            ξ ∈ SHC →
              ξ ≠ ζ →
                Section1.scalarProduct G (τ (ζ - ξ))
                    (τ (Section10.muColumn μ j0 - ζ)) = -1 := by
  intro h11 hNotation hSHC hζ hξ hξζ
  classical
  let α : Section1.ClassFunction M := ζ - ξ
  let β : Section1.ClassFunction M := Section10.muColumn μ j0 - ζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hξDegree : Section1.degree ξ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ξ p q h11 hSHC hξ
  have hcolDegree :
      Section1.degree (Section10.muColumn μ j0) = (Nat.card W1 : ℂ) := by
    have hbase : ∀ i : I, Section1.degree (μ i j0) = (1 : ℂ) :=
      Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
        hNotation
    have hdegcol :=
      Section10.degree_muColumn_eq_card_mul_of_degree_eq (μ := μ) (j := j0) hbase
    have hcardI :=
      Section10.uniformMu_card_I_eq_card_W1_of_hypothesis_10_1_supported_data
        h11.1 hNotation
    have hcardIC : (Fintype.card I : ℂ) = (Nat.card W1 : ℂ) := by
      exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using hcardI :
        Fintype.card I = Nat.card W1)
    simpa [hcardIC] using hdegcol
  have hαDegree : Section1.degree α = 0 := by
    change Section1.degree ζ - Section1.degree ξ = 0
    rw [hζDegree, hξDegree]
    ring
  have hβDegree : Section1.degree β = 0 := by
    change Section1.degree (Section10.muColumn μ j0) - Section1.degree ζ = 0
    rw [hcolDegree, hζDegree]
    ring
  have hNotationFull := hNotation
  have h46 :=
    Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
      h11.1 hNotationFull
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotationFull hSHC hζ
  have hξIrr : Section1.IsIrreducibleCharacterOnGroup ξ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotationFull hSHC hξ
  have hζClass : Section1.IsClassFunction ζ :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup hζIrr
  have hξClass : Section1.IsClassFunction ξ :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup hξIrr
  have hcolClass : Section1.IsClassFunction (Section10.muColumn μ j0) := by
    intro x g
    rw [Section10.muColumn]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _hi =>
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup
        (Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData
          hNotationFull i j0) x g)
  have hαClass : Section1.IsClassFunction α := by
    intro x g
    dsimp [α]
    simp [hζClass x g, hξClass x g]
  have hβClass : Section1.IsClassFunction β := by
    intro x g
    dsimp [β]
    simp [hcolClass x g, hζClass x g]
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hξS : ξ ∈ S := ((hSHC.2 ξ).mp hξ).1
  have hζDerived :=
    Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
      h11.1 hζS
  have hξDerived :=
    Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
      h11.1 hξS
  have hcolDerived :=
    Section10.muColumn_supportedOn_derived_of_section10FourSixNotationSupportedData
      hNotationFull j0
  have hαDerived :
      Section1.supportedOn α ((derivedSubgroup M : Subgroup M) : Set M) :=
    Section5.supportedOn_sub hζDerived hξDerived
  have hβDerived :
      Section1.supportedOn β ((derivedSubgroup M : Subgroup M) : Set M) :=
    Section5.supportedOn_sub hcolDerived hζDerived
  have hαSuppExact :=
    Section10.supportedOn_primeDadeA0_of_supportedOn_derivedSubgroup_degree_zero
      hNotationFull h46 hαClass hαDerived hαDegree
  have hβSuppExact :=
    Section10.supportedOn_primeDadeA0_of_supportedOn_derivedSubgroup_degree_zero
      hNotationFull h46 hβClass hβDerived hβDegree
  have hτIso :
      Section4Scratch.tau_isometry_on_primeDadeA0_statement
        (W1.subgroupOf M) (W2.subgroupOf M) W A τ := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
        hNotationFull with ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    exact hFullRest.2.2.2.2.2.2.2.2.1
  have hτsp :
      Section1.scalarProduct G (τ α) (τ β) =
        Section1.scalarProduct M α β :=
    hτIso α β hαClass hβClass hαSuppExact hβSuppExact
  have hμζ :
      Section1.scalarProduct M (Section10.muColumn μ j0) ζ = 0 :=
    theorem_11_8_muColumn_SHC_scalarProduct_eq_zero_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotationFull hSHC hζ
  have hμξ :
      Section1.scalarProduct M (Section10.muColumn μ j0) ξ = 0 :=
    theorem_11_8_muColumn_SHC_scalarProduct_eq_zero_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotationFull hSHC hξ
  have hζμ : Section1.scalarProduct M ζ (Section10.muColumn μ j0) = 0 := by
    simpa [Section1.scalarProduct_star_swap] using congrArg star hμζ
  have hξμ : Section1.scalarProduct M ξ (Section10.muColumn μ j0) = 0 := by
    simpa [Section1.scalarProduct_star_swap] using congrArg star hμξ
  have hζself : Section1.scalarProduct M ζ ζ = 1 :=
    Section10.scalarProduct_irreducible_self hζIrr
  have hξζsp : Section1.scalarProduct M ξ ζ = 0 :=
    Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hξIrr hζIrr hξζ
  have hlocal : Section1.scalarProduct M α β = -1 := by
    dsimp [α, β]
    rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
      Section5.scalarProduct_sub_right_pf53, hζμ, hζself, hξμ, hξζsp]
    ring
  change Section1.scalarProduct G (τ α) (τ β) = -1
  rw [hτsp, hlocal]


private theorem signedIrreducible_eq_left_or_neg_right_of_sub_scalarProduct_eq_one
    {G : Type u}
    [Group G]
    [Finite G]
    (a b c : Section1.ClassFunction G) :
    Section3.IsSignedIrreducibleCharacter a →
      Section3.IsSignedIrreducibleCharacter b →
        Section3.IsSignedIrreducibleCharacter c →
          Section1.scalarProduct G (a - b) c = 1 →
            c = a ∨ c = -b := by
  intro ha hb hc hsub
  rw [Section5.scalarProduct_sub_left_pf53] at hsub
  by_cases hac : Section1.scalarProduct G a c = 0
  · right
    apply Section5.eq_neg_of_scalarProduct_eq_neg_one_signed_pf59 hb hc
    rw [hac] at hsub
    linear_combination -hsub
  · rcases Section5.signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
      ha hc hac with hca | hca
    · exact Or.inl hca
    · have haa : Section1.scalarProduct G a a = 1 :=
        Section5.scalarProduct_self_of_signedIrreducible_pf54 ha
      have hacneg : Section1.scalarProduct G a c = -1 := by
        rw [hca]
        rw [show (-a : Section1.ClassFunction G) = (-1 : ℂ) • a by
          ext g
          simp]
        rw [Section1.scalarProduct_smul_right, haa]
        norm_num
      have hbc : Section1.scalarProduct G b c = -2 := by
        rw [hacneg] at hsub
        linear_combination -hsub
      have hbcnz : Section1.scalarProduct G b c ≠ 0 := by rw [hbc]; norm_num
      rcases Section5.signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
          hb hc hbcnz with hcb | hcb
      · have hbb : Section1.scalarProduct G b b = 1 :=
          Section5.scalarProduct_self_of_signedIrreducible_pf54 hb
        rw [hcb, hbb] at hbc
        norm_num at hbc
      · have hbb : Section1.scalarProduct G b b = 1 :=
          Section5.scalarProduct_self_of_signedIrreducible_pf54 hb
        have hbcneg : Section1.scalarProduct G b c = -1 := by
          rw [hcb]
          rw [show (-b : Section1.ClassFunction G) = (-1 : ℂ) • b by
            ext g
            simp]
          rw [Section1.scalarProduct_smul_right, hbb]
          norm_num
        rw [hbcneg] at hbc
        norm_num at hbc


private theorem coherentExtension_image_conjugate_of_antireal_difference
    {G : Type u}
    [Group G]
    [Finite G]
    (a b : Section1.ClassFunction G) :
    Section3.IsSignedIrreducibleCharacter a →
      Section3.IsSignedIrreducibleCharacter b →
        Section1.scalarProduct G a b = 0 →
          Section1.scalarProduct G b b = 1 →
            Section1.conjugateCharacter (a - b) = -(a - b) →
              Section1.conjugateCharacter a = b := by
  intro ha hb hab hbb hdiff
  have hconja := Section5.isSignedIrreducibleCharacter_conjugateCharacter_pf59 ha
  have hconjb := Section5.isSignedIrreducibleCharacter_conjugateCharacter_pf59 hb
  have hsp :
      Section1.scalarProduct G
        (Section1.conjugateCharacter a - Section1.conjugateCharacter b) b = 1 := by
    have hconjSub :
        Section1.conjugateCharacter a - Section1.conjugateCharacter b = -(a - b) := by
      calc
        Section1.conjugateCharacter a - Section1.conjugateCharacter b =
            Section1.conjugateCharacter (a - b) := by
              ext g
              simp [Section1.conjugateCharacter]
        _ = -(a - b) := hdiff
    rw [hconjSub]
    rw [show (-(a - b) : Section1.ClassFunction G) = (-1 : ℂ) • (a - b) by
      ext g
      simp,
      Section1.scalarProduct_smul_left, Section5.scalarProduct_sub_left_pf53,
      hab, hbb]
    norm_num
  rcases signedIrreducible_eq_left_or_neg_right_of_sub_scalarProduct_eq_one
      (Section1.conjugateCharacter a) (Section1.conjugateCharacter b) b
      hconja hconjb hb hsp with hEq | hEq
  · exact hEq.symm
  · exfalso
    have hbad : Section1.conjugateCharacter b = -b := by
      have hneg := congrArg (fun x : Section1.ClassFunction G => -x) hEq
      simpa using hneg.symm
    exact Section5.conjugateCharacter_ne_neg_of_signedIrreducible_pf59 hb hbad

private noncomputable def theorem_11_8_scalarProductLinear
    {G : Type u}
    [Group G]
    [Finite G]
    (η : Section1.ClassFunction G) :
    Section1.ClassFunction G →ₗ[ℂ] ℂ where
  toFun := fun φ => Section1.scalarProduct G φ η
  map_add' := by
    intro φ ψ
    exact Section1.scalarProduct_add_left φ ψ η
  map_smul' := by
    intro c φ
    exact Section1.scalarProduct_smul_left c φ η


private noncomputable def theorem_11_8_dualCoherentMap
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    (τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ η : Section1.ClassFunction M) :
    Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G :=
  τ₁ -
    (theorem_11_8_scalarProductLinear ζ).smulRight (τ₁ ζ + τ₁ η) -
      (theorem_11_8_scalarProductLinear η).smulRight (τ₁ ζ + τ₁ η)

private theorem theorem_11_8_dualCoherentMap_apply_pair
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    (τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ η : Section1.ClassFunction M) :
    Section1.scalarProduct M ζ ζ = 1 →
      Section1.scalarProduct M η η = 1 →
        Section1.scalarProduct M ζ η = 0 →
          Section1.scalarProduct M η ζ = 0 →
            theorem_11_8_dualCoherentMap τ₁ ζ η ζ = -τ₁ η ∧
              theorem_11_8_dualCoherentMap τ₁ ζ η η = -τ₁ ζ := by
  intro hζζ hηη hζη hηζ
  constructor
  · simp [theorem_11_8_dualCoherentMap, theorem_11_8_scalarProductLinear,
      hζζ, hζη]
  · simp [theorem_11_8_dualCoherentMap, theorem_11_8_scalarProductLinear,
      hηη, hηζ]

private theorem isCoherentExtension_of_basis_gram_virtual_agreement
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    (S1 : Finset (Section1.ClassFunction M))
    (τ ν : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
    (∀ i j : S1,
      Section1.scalarProduct G (ν i) (ν j) =
        Section1.scalarProduct M i j) →
      (∀ i : S1, Theory.Character.IsVirtualCharacter (ν i)) →
        Section5.agreesOnIntegerSpanOn S1 Section5.puncturedSet τ ν →
          Section7.isCoherentExtension S1 τ ν := by
  intro hgram hvirt hagree
  refine ⟨?_, ?_, hagree⟩
  · intro φ ψ hφ hψ
    rcases hφ with ⟨v, rfl⟩
    rcases hψ with ⟨w, rfl⟩
    rw [Section5.map_evalCoeff, Section5.map_evalCoeff]
    exact Section5.scalarProduct_evalCoeff_eq_of_gram_eq
      (fun i : S1 => (i : Section1.ClassFunction M))
      (fun i : S1 => ν (i : Section1.ClassFunction M)) hgram v w
  · intro φ hφ
    rcases hφ with ⟨v, rfl⟩
    rw [Section5.map_evalCoeff]
    exact Section5.isVirtualCharacter_evalCoeff_pf56
      (fun i : S1 => ν (i : Section1.ClassFunction M)) hvirt v

private theorem theorem_11_8_dualCoherentMap_isCoherentExtension
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    (S1 : Finset (Section1.ClassFunction M))
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ η : Section1.ClassFunction M) :
    ζ ∈ S1 →
      η ∈ S1 →
        (∀ ξ : Section1.ClassFunction M, ξ ∈ S1 → ξ = ζ ∨ ξ = η) →
          ζ ≠ η →
            Section1.IsIrreducibleCharacterOnGroup ζ →
              Section1.IsIrreducibleCharacterOnGroup η →
                Section1.degree η = Section1.degree ζ →
                  Section1.degree ζ ≠ 0 →
                    Section7.isCoherentExtension S1 τ τ₁ →
                      Section7.isCoherentExtension S1 τ
                      (theorem_11_8_dualCoherentMap τ₁ ζ η) := by
  intro hζ hη hpair hζη hζIrr hηIrr hηDegree hζDegree hExt
  classical
  let ν := theorem_11_8_dualCoherentMap τ₁ ζ η
  have hζζ : Section1.scalarProduct M ζ ζ = 1 :=
    Section10.scalarProduct_irreducible_self hζIrr
  have hηη : Section1.scalarProduct M η η = 1 :=
    Section10.scalarProduct_irreducible_self hηIrr
  have hζηsp : Section1.scalarProduct M ζ η = 0 :=
    Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr hηIrr hζη
  have hηζsp : Section1.scalarProduct M η ζ = 0 :=
    Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hηIrr hζIrr hζη.symm
  rcases theorem_11_8_dualCoherentMap_apply_pair τ₁ ζ η
      hζζ hηη hζηsp hηζsp with ⟨hνζ, hνη⟩
  have hτζζ := hExt.1 ζ ζ (Section5.integerSpan_of_mem S1 hζ)
    (Section5.integerSpan_of_mem S1 hζ)
  have hτηη := hExt.1 η η (Section5.integerSpan_of_mem S1 hη)
    (Section5.integerSpan_of_mem S1 hη)
  have hτζη := hExt.1 ζ η (Section5.integerSpan_of_mem S1 hζ)
    (Section5.integerSpan_of_mem S1 hη)
  have hτηζ := hExt.1 η ζ (Section5.integerSpan_of_mem S1 hη)
    (Section5.integerSpan_of_mem S1 hζ)
  have hnegsp (a b : Section1.ClassFunction G) :
      Section1.scalarProduct G (-a) (-b) = Section1.scalarProduct G a b := by
    rw [show (-a : Section1.ClassFunction G) = (-1 : ℂ) • a by ext g; simp,
      show (-b : Section1.ClassFunction G) = (-1 : ℂ) • b by ext g; simp,
      Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_right]
    norm_num
  have hgram : ∀ i j : S1,
      Section1.scalarProduct G (ν i) (ν j) =
        Section1.scalarProduct M i j := by
    intro i j
    rcases hpair i i.2 with hi | hi <;> rcases hpair j j.2 with hj | hj
    · simp only [hi, hj, ν, hνζ]
      rw [hnegsp, hτηη, hηη, hζζ]
    · simp only [hi, hj, ν, hνζ, hνη]
      rw [hnegsp, hτηζ, hηζsp, hζηsp]
    · simp only [hi, hj, ν, hνζ, hνη]
      rw [hnegsp, hτζη, hζηsp, hηζsp]
    · simp only [hi, hj, ν, hνη]
      rw [hnegsp, hτζζ, hζζ, hηη]
  have hvirt : ∀ i : S1, Theory.Character.IsVirtualCharacter (ν i) := by
    intro i
    rcases hpair i i.2 with hi | hi
    · rw [hi, hνζ]
      exact Section2.isVirtualCharacter_neg
        (hExt.2.1 η (Section5.integerSpan_of_mem S1 hη))
    · rw [hi, hνη]
      exact Section2.isVirtualCharacter_neg
        (hExt.2.1 ζ (Section5.integerSpan_of_mem S1 hζ))
  apply isCoherentExtension_of_basis_gram_virtual_agreement S1 τ ν hgram hvirt
  intro φ hφ
  rcases hφ with ⟨⟨v, hv⟩, hφSupp⟩
  let c : ℂ := ∑ i : S1, (v i : ℂ)
  have hdegreeBasis : ∀ i : S1, Section1.degree (i : Section1.ClassFunction M) =
      Section1.degree ζ := by
    intro i
    rcases hpair i i.2 with hi | hi
    · rw [hi]
    · rw [hi]
      exact hηDegree
  have hφDegree : Section1.degree φ = c * Section1.degree ζ := by
    have hdegreeBasisOne : ∀ i : S1, i.1 1 = ζ 1 := by
      intro i
      simpa [Section1.degree] using hdegreeBasis i
    rw [hv]
    simp only [Section1.evalCoeff, Section1.degree, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [hdegreeBasisOne]
    rw [← Finset.sum_mul]
  have hφDegreeZero : Section1.degree φ = 0 :=
    (Section5.supportedOn_puncturedSet_iff_degree_eq_zero φ).1 hφSupp
  have hc : c = 0 := by
    rw [hφDegree] at hφDegreeZero
    exact (mul_eq_zero.mp hφDegreeZero).resolve_right hζDegree
  have hspBasis : ∀ i : S1,
      Section1.scalarProduct M i ζ + Section1.scalarProduct M i η = 1 := by
    intro i
    rcases hpair i i.2 with hi | hi
    · rw [hi, hζζ, hζηsp]
      ring
    · rw [hi, hηζsp, hηη]
      ring
  have hspζ : Section1.scalarProduct M φ ζ =
      ∑ i : S1, (v i : ℂ) * Section1.scalarProduct M i ζ := by
    rw [hv]
    simp only [Section1.evalCoeff]
    have hsumfun :
        (∑ i : S1, (v i : ℂ) • (i : Section1.ClassFunction M)) =
          fun g => ∑ i : S1, ((v i : ℂ) • (i : Section1.ClassFunction M)) g := by
      ext g
      simp
    rw [hsumfun, Section1.scalarProduct_fintype_sum_left]
    simp_rw [Section1.scalarProduct_smul_left]
  have hspη : Section1.scalarProduct M φ η =
      ∑ i : S1, (v i : ℂ) * Section1.scalarProduct M i η := by
    rw [hv]
    simp only [Section1.evalCoeff]
    have hsumfun :
        (∑ i : S1, (v i : ℂ) • (i : Section1.ClassFunction M)) =
          fun g => ∑ i : S1, ((v i : ℂ) • (i : Section1.ClassFunction M)) g := by
      ext g
      simp
    rw [hsumfun, Section1.scalarProduct_fintype_sum_left]
    simp_rw [Section1.scalarProduct_smul_left]
  have hcoeffZero :
      Section1.scalarProduct M φ ζ + Section1.scalarProduct M φ η = 0 := by
    rw [hspζ, hspη, ← Finset.sum_add_distrib]
    calc
      ∑ i : S1,
          ((v i : ℂ) * Section1.scalarProduct M i ζ +
            (v i : ℂ) * Section1.scalarProduct M i η) =
          ∑ i : S1, (v i : ℂ) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [← mul_add, hspBasis]
            simp
      _ = c := rfl
      _ = 0 := hc
  have hτAgree : τ₁ φ = τ φ := hExt.2.2 φ ⟨⟨v, hv⟩, hφSupp⟩
  change theorem_11_8_dualCoherentMap τ₁ ζ η φ = τ φ
  rw [theorem_11_8_dualCoherentMap]
  change τ₁ φ - Section1.scalarProduct M φ ζ • (τ₁ ζ + τ₁ η) -
      Section1.scalarProduct M φ η • (τ₁ ζ + τ₁ η) = τ φ
  have hcorrection :
      Section1.scalarProduct M φ ζ • (τ₁ ζ + τ₁ η) +
          Section1.scalarProduct M φ η • (τ₁ ζ + τ₁ η) = 0 := by
    rw [← add_smul, hcoeffZero, zero_smul]
  calc
    τ₁ φ - Section1.scalarProduct M φ ζ • (τ₁ ζ + τ₁ η) -
          Section1.scalarProduct M φ η • (τ₁ ζ + τ₁ η) =
        τ₁ φ -
          (Section1.scalarProduct M φ ζ • (τ₁ ζ + τ₁ η) +
            Section1.scalarProduct M φ η • (τ₁ ζ + τ₁ η)) := by abel
    _ = τ₁ φ := by rw [hcorrection, sub_zero]
    _ = τ φ := hτAgree


private theorem theorem_11_8_coherentExtension_image_conjugate_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section7.isCoherentExtension SHC τ τ₁ →
              Section1.conjugateCharacter (τ₁ ζ) =
                τ₁ (Section1.conjugateCharacter ζ) := by
  intro h11 hNotation hSHC hζ hExt
  classical
  let ζbar : Section1.ClassFunction M := Section1.conjugateCharacter ζ
  have hζbar : ζbar ∈ SHC := by
    dsimp [ζbar]
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ζ hζ
  have hζS : ζ ∈ S := theorem_11_8_SHC_subset_S hSHC hζ
  have hζbarS : ζbar ∈ S := theorem_11_8_SHC_subset_S hSHC hζbar
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζbarDegree : Section1.degree ζbar = Section1.degree ζ := by
    rw [theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζbar p q h11 hSHC hζbar,
      hζDegree]
  have hNotationFull := hNotation
  rcases hNotation with
    ⟨_MFsrc, _Ms, _Abook, A0book, _A1book, hSource,
      _hW, _hA0, _h46, _h33, _hIso, _hVirt, _hPrin, _hσAgreeCyc,
        _h45, _h48, _hTauA0, _hFull⟩
  rcases hSource with
    ⟨_hApre, _hA0sub, hNotationSrc, H_A0, hA0M, hτDade⟩
  have hgapCFOn : Section2.CFOn M A0book (ζ - ζbar) :=
    Section10.derivedInducedFamily_sub_CFon_A0book_of_supported
      h11.1 hNotationSrc hζS hζbarS hζbarDegree.symm
  have hnegGapCFOn : Section2.CFOn M A0book (-(ζ - ζbar)) := by
    constructor
    · intro x g
      simpa using congrArg Neg.neg (hgapCFOn.1 x g)
    · intro x hx
      simp [hgapCFOn.2 x hx]
  have hconjGap :
      Section1.conjugateCharacter (ζ - ζbar) = -(ζ - ζbar) := by
    ext x
    simp [ζbar, Section1.conjugateCharacter]
  have hτAnti :
      Section1.conjugateCharacter (τ (ζ - ζbar)) = -(τ (ζ - ζbar)) := by
    calc
      Section1.conjugateCharacter (τ (ζ - ζbar)) =
          Section1.conjugateCharacter
            (Section2.dadeTransform H_A0 hA0M.subset_L (ζ - ζbar)) := by
            rw [hτDade (ζ - ζbar) hgapCFOn]
      _ = Section2.dadeTransform H_A0 hA0M.subset_L
            (Section1.conjugateCharacter (ζ - ζbar)) :=
          Section12.conjugateCharacter_dadeTransform
            H_A0 hA0M.subset_L (ζ - ζbar)
      _ = Section2.dadeTransform H_A0 hA0M.subset_L (-(ζ - ζbar)) := by
            rw [hconjGap]
      _ = τ (-(ζ - ζbar)) := (hτDade (-(ζ - ζbar)) hnegGapCFOn).symm
      _ = -(τ (ζ - ζbar)) := by rw [map_neg]
  have hagree : τ₁ (ζ - ζbar) = τ (ζ - ζbar) :=
    Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
      hExt hζ hζbar hζbarDegree.symm
  have hdiffAnti :
      Section1.conjugateCharacter (τ₁ ζ - τ₁ ζbar) =
        -(τ₁ ζ - τ₁ ζbar) := by
    rw [← map_sub, hagree, hτAnti]
  have hζIrr := theorem_11_9_SHC_irreducible_of_hypothesis
    M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
    h11 hNotationFull hSHC hζ
  have hζbarIrr := theorem_11_9_SHC_irreducible_of_hypothesis
    M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζbar p q
    h11 hNotationFull hSHC hζbar
  have hζne : ζ ≠ ζbar := by
    have hζS' : ζ ∈ S := theorem_11_8_SHC_subset_S hSHC hζ
    simpa [ζbar] using
      (Section10.hypothesis_5_2_a_of_hypothesis_10_1_supported_data
        h11.1 ⟨ζ, hζS'⟩).2
  have hsourceOrth : Section1.scalarProduct M ζ ζbar = 0 :=
    Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr hζbarIrr hζne
  have himageOrth : Section1.scalarProduct G (τ₁ ζ) (τ₁ ζbar) = 0 := by
    rw [hExt.1 ζ ζbar (Section5.integerSpan_of_mem SHC hζ)
      (Section5.integerSpan_of_mem SHC hζbar), hsourceOrth]
  have himageSelf : Section1.scalarProduct G (τ₁ ζbar) (τ₁ ζbar) = 1 := by
    rw [hExt.1 ζbar ζbar (Section5.integerSpan_of_mem SHC hζbar)
      (Section5.integerSpan_of_mem SHC hζbar)]
    exact Section10.scalarProduct_irreducible_self hζbarIrr
  exact coherentExtension_image_conjugate_of_antireal_difference
    (τ₁ ζ) (τ₁ ζbar)
    (theorem_11_8_coherentExtension_image_signed SHC τ τ₁ ζ hζ hζIrr hExt)
    (theorem_11_8_coherentExtension_image_signed SHC τ τ₁ ζbar hζbar hζbarIrr hExt)
    himageOrth himageSelf hdiffAnti


private theorem theorem_11_8_3_realityData_of_conjugate_alpha
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d n : ℕ)
    (δ : ℤ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hζ : ζ ∈ SHC)
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ)
    (hExt : Section7.isCoherentExtension SHC τ τ₁)
    (hδ : δ = 1)
    (hTauAlphaConjugate :
      ∀ j : J, j ≠ j0 →
        Section1.conjugateCharacter
            (τ (Section10.alphaChar μ ζ n δ j0 i0 j)) =
          τ (Section1.conjugateCharacter
            (Section10.alphaChar μ ζ n δ j0 i0 j))) :
    theorem_11_8_3_realityData τ τ₁ μ
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0))
      ζ n δ j0 := by
  classical
  intro i j hj
  let ζbar : Section1.ClassFunction M := Section1.conjugateCharacter ζ
  have hζbar : ζbar ∈ SHC := by
    dsimp [ζbar]
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ζ hζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζbarDegree : Section1.degree ζbar = Section1.degree ζ := by
    rw [theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζbar p q h11 hSHC hζbar,
      hζDegree]
  have hGap : τ (ζ - ζbar) = τ₁ ζ - τ₁ ζbar := by
    have hagree : τ₁ (ζ - ζbar) = τ (ζ - ζbar) :=
      Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
        hExt hζ hζbar hζbarDegree.symm
    rw [← hagree, map_sub]
  have hTauOneConjugate :
      Section1.conjugateCharacter (τ₁ ζ) = τ₁ ζbar := by
    simpa [ζbar] using
      theorem_11_8_coherentExtension_image_conjugate_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁
        ζ p q h11 hNotation hSHC hζ hExt
  rcases
      Section10.exists_conjugate_baseRow_omega_mu_index_of_section10FourSixNotationSupportedData
        hNotation hj with
    ⟨k, hk, _hkj, hOmegaConjugate, hMuConjugate⟩
  have hSigmaRow :=
    Section10.ambientRelativePF39BaseRowConjugateData_of_section10FourSixNotationSupportedData
      hNotation
  have hSigmaConjugate :
      Section1.conjugateCharacter (σ (ω i0 j)) = σ (ω i0 k) := by
    rw [← hSigmaRow j hj, hOmegaConjugate]
  have hNotationFields := hNotation
  rcases hNotationFields with
    ⟨_MFsrc, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, _hA0, _h46, hω, _hIso, _hVirt, hPrin, _hσAgreeCyc,
      _h45, _h48, _hTauA0, _hFull⟩
  have hSigmaBaseReal :
      Section1.conjugateCharacter (σ (ω i0 j0)) = σ (ω i0 j0) := by
    rw [hω.principal, hPrin,
      Section1.conjugateCharacter_principalCharacter]
  rcases
      Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
        hNotation with
    ⟨σM, _xChar, _H_A, _H_A0, hSupported⟩
  rcases hSupported with
    ⟨_h46full, _hW2K, _h31, _hIsoFull, _hVirtFull, _hClassFull,
      _hPrinFull, _h22A, hRest⟩
  rcases hRest with
    ⟨hωFull, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc,
      _hTauA0full⟩
  have hMuBase : μ i0 j0 = Section1.principalCharacter M :=
    (Section4.proposition_4_4_base
      (W1.subgroupOf M) (W2.subgroupOf M) W I J i0 j0 ω σM μ
      (fun j => (δSign j : ℂ)) hωFull h43b).2
  have hAlphaConjugate :
      Section1.conjugateCharacter
          (Section10.alphaChar μ ζ n δ j0 i0 j) =
        Section10.alphaChar μ ζ n δ j0 i0 k +
          (n : ℂ) • (ζ - ζbar) := by
    ext x
    have hMuConjugate_x := congrFun hMuConjugate x
    simp [Section1.conjugateCharacter] at hMuConjugate_x
    simp [Section10.alphaChar, Section1.conjugateCharacter, ζbar, hδ,
      hMuConjugate_x, hMuBase]
    ring
  have hTauAlpha :
      Section1.conjugateCharacter
          (τ (Section10.alphaChar μ ζ n δ j0 i0 j)) =
        τ (Section10.alphaChar μ ζ n δ j0 i0 k) +
          (n : ℂ) • (τ₁ ζ - τ₁ ζbar) := by
    rw [hTauAlphaConjugate j hj, hAlphaConjugate, map_add, map_smul,
      hGap]
  let β : I → J → Section1.ClassFunction G :=
    theorem_11_8_3_betaCandidate τ τ₁ μ
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0
  have hConjugateBeta :
      Section1.conjugateCharacter (β i0 j) = β i0 k := by
    calc
      Section1.conjugateCharacter (β i0 j) =
          Section1.conjugateCharacter
              (τ (Section10.alphaChar μ ζ n δ j0 i0 j)) -
            (Section1.conjugateCharacter (σ (ω i0 j)) -
              Section1.conjugateCharacter (σ (ω i0 j0))) +
            (n : ℂ) • Section1.conjugateCharacter (τ₁ ζ) := by
          ext x
          simp [β, theorem_11_8_3_betaCandidate,
            Section1.conjugateCharacter]
      _ =
          (τ (Section10.alphaChar μ ζ n δ j0 i0 k) +
              (n : ℂ) • (τ₁ ζ - τ₁ ζbar)) -
            (σ (ω i0 k) - σ (ω i0 j0)) +
            (n : ℂ) • τ₁ ζbar := by
          rw [hTauAlpha, hSigmaConjugate, hSigmaBaseReal,
            hTauOneConjugate]
      _ = β i0 k := by
          dsimp [β, theorem_11_8_3_betaCandidate]
          module
  have hColumn : β i j = β i0 j :=
    theorem_11_8_3_betaCandidate_same_column
      (S1 := SHC) hNotation hUniform hδ hζ hExt i hj
  have hRow : β i0 j = β i0 k :=
    theorem_11_8_3_betaCandidate_same_row
      (S1 := SHC) hNotation hUniform hδ hζ hExt i0 hj hk
  calc
    Section1.conjugateCharacter (β i j) =
        Section1.conjugateCharacter (β i0 j) := congrArg _ hColumn
    _ = β i0 k := hConjugateBeta
    _ = β i0 j := hRow.symm
    _ = β i j := hColumn.symm


private theorem theorem_11_8_3_realityData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d n : ℕ)
    (δ : ℤ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hζ : ζ ∈ SHC)
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ)
    (hExt : Section7.isCoherentExtension SHC τ τ₁)
    (hδ : δ = 1) :
    theorem_11_8_3_realityData τ τ₁ μ
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0))
      ζ n δ j0 := by
  classical
  apply theorem_11_8_3_realityData_of_conjugate_alpha
    M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁
      ζ p q d n δ h11 hNotation hSHC hζ hUniform hExt hδ
  intro j hj
  have hNotationFields := hNotation
  rcases hNotationFields with
    ⟨_MFsrc, _Ms, _Abook, A0book, _A1book, hSource,
      _hW, _hA0, _h46, _hω, _hIso, _hVirt, _hPrin, _hσAgreeCyc,
      _h45, _h48, _hTauIso, _hFull⟩
  have hSourceFields := hSource
  rcases hSourceFields with
    ⟨_hApre, _hA0sub, _hNotationSrc, H_A0, hA0M, hTauSource⟩
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  let α : Section1.ClassFunction M :=
    Section10.alphaChar μ ζ n δ j0 i0 j
  have hAlphaCFOn : Section2.CFOn M A0book α := by
    dsimp [α]
    exact Section10.alphaChar_CFOn_source_A0book_of_supported
      h11.1 hNotation hSource hζS hζIrr hζDegree hUniform hδ hj
  have hConjugateAlphaCFOn :
      Section2.CFOn M A0book (Section1.conjugateCharacter α) := by
    constructor
    · intro x g
      simpa [Section1.conjugateCharacter] using
        congrArg star (hAlphaCFOn.1 x g)
    · intro x hx
      simp [Section1.conjugateCharacter, hAlphaCFOn.2 x hx]
  calc
    Section1.conjugateCharacter (τ α) =
        Section1.conjugateCharacter
          (Section2.dadeTransform H_A0 hA0M.subset_L α) := by
      rw [hTauSource α hAlphaCFOn]
    _ = Section2.dadeTransform H_A0 hA0M.subset_L
          (Section1.conjugateCharacter α) :=
      Section12.conjugateCharacter_dadeTransform
        H_A0 hA0M.subset_L α
    _ = τ (Section1.conjugateCharacter α) :=
      (hTauSource (Section1.conjugateCharacter α) hConjugateAlphaCFOn).symm

set_option maxHeartbeats 2000000 in

private theorem theorem_11_8_2_projectionData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d n u : ℕ)
    (δ : ℤ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hζ : ζ ∈ SHC)
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ)
    (hCount : theorem_11_8_1_characterCountData SHC j0 μ q u)
    (hExt : Section7.isCoherentExtension SHC τ τ₁)
    (hdu : d = u)
    (hδ : δ = 1)
    (hncard : n = SHC.card) :
    ∀ i j, j ≠ j0 →
      ∃ X : Section1.ClassFunction G, ∃ a : ℕ,
        theorem_11_8_2_projectionData (SHC.image τ₁) τ τ₁
          (Section10.alphaChar μ ζ n δ j0 i j) ζ X
          (σ (ω i j)) (σ (ω i j0)) a n := by
  classical
  intro i j hj
  let α : Section1.ClassFunction M :=
    Section10.alphaChar μ ζ n δ j0 i j
  let φ : Section1.ClassFunction G := τ α
  let T : Section1.ClassFunction G :=
    Finset.sum (SHC.image τ₁) (fun psi => psi)
  have hqPrime : Nat.Prime q :=
    (theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).2.1
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H,
        _hH0normM, _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1,
        _hPDef, _hOdd, _h92⟩
    exact hqW1
  have hnpos : 0 < n := hUniform.2.2.2.2.2.1
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (q : ℂ) := by
    rw [theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ, hqW1]
  have hmuIrr : ∀ k l,
      Section1.IsIrreducibleCharacterOnGroup (μ k l) :=
    Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData hNotation
  have hmuDegree : Section1.degree (μ i j) = (u : ℂ) := by
    rw [← hdu]
    exact hUniform.2.2.2.2.2.2.1 i j hj
  have hbaseDegree : Section1.degree (μ i j0) = 1 :=
    Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
      hNotation i
  have hSHCNonempty : SHC.Nonempty := ⟨ζ, hζ⟩
  have hqpos : 0 < q := hqPrime.pos
  have hu_gt_q : q < u := by
    have hone_le_card : 1 ≤ SHC.card := Finset.one_le_card.mpr hSHCNonempty
    calc
      q = 1 * q := by simp
      _ ≤ SHC.card * q := Nat.mul_le_mul_right q hone_le_card
      _ < SHC.card * q + 1 := Nat.lt_succ_self _
      _ = u := hCount.2.1.symm
  have hmu_ne_zeta : μ i j ≠ ζ := by
    intro hEq
    have hdeg := congrArg Section1.degree hEq
    rw [hmuDegree, hζDegree] at hdeg
    exact (Nat.ne_of_gt hu_gt_q) (by exact_mod_cast hdeg)
  have hbase_ne_zeta : μ i j0 ≠ ζ := by
    intro hEq
    have hdeg := congrArg Section1.degree hEq
    rw [hbaseDegree, hζDegree] at hdeg
    have hqne : q ≠ 1 := hqPrime.ne_one
    exact hqne (by exact_mod_cast hdeg.symm)
  have hmu_ne_base : μ i j ≠ μ i j0 := by
    intro hEq
    have hdeg := congrArg Section1.degree hEq
    rw [hmuDegree, hbaseDegree] at hdeg
    have hu_gt_one : 1 < u := lt_of_lt_of_le hqPrime.one_lt hu_gt_q.le
    exact (Nat.ne_of_gt hu_gt_one) (by exact_mod_cast hdeg)
  have hAlphaDegree : Section1.degree α = 0 := by
    have hdn := hUniform.2.2.2.2.2.2.2.2
    rw [hδ] at hdn
    have hdnNat : d = n * Nat.card W1 + 1 := by exact_mod_cast hdn
    have hmuOne : μ i j 1 = (d : ℂ) := by
      simpa [Section1.degree] using
        hUniform.2.2.2.2.2.2.1 i j hj
    have hbaseOne : μ i j0 1 = 1 := by
      simpa [Section1.degree] using hbaseDegree
    have hζOne : ζ 1 = (Nat.card W1 : ℂ) := by
      simpa [Section1.degree, hqW1] using hζDegree
    dsimp [α, Section10.alphaChar, Section1.degree]
    rw [hmuOne, hbaseOne, hζOne]
    norm_num [hδ, hdnNat, Nat.cast_add, Nat.cast_mul]
  rcases
      Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
        hNotation with
    ⟨σM, _xChar, _H_A, _H_A0, hSupported⟩
  rcases hSupported with
    ⟨h46, hW2K, h31, hSigmaIso, hSigmaVirt, _hSigmaClass,
      _hSigmaPrin, _h22A, hSupportedRest⟩
  rcases hSupportedRest with
    ⟨hω, h43b, h43c, _h43d, _h45a, _h45b, _hTauCyc,
      hTauA0, hTauIso, _hTauPunct, hTauVirt, _hPF39⟩
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζDerived :=
    Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
      h11.1 hζS
  have hDeltaSignJ : (δSign j : ℂ) = (δ : ℂ) := by
    exact_mod_cast hUniform.2.2.2.2.2.2.2.1 j hj
  have hAlphaSupport :
      Section1.supportedOn α
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    simpa [α] using
      Section10.alphaChar_supportedOn_primeDadeA0_of_bridge_data
        hNotation
          (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
            h11.1 hNotation)
          hζIrr hζDerived hAlphaDegree hDeltaSignJ
  have hζVirt : Theory.Character.IsVirtualCharacter ζ :=
    Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup hζIrr
  have hmuVirt : ∀ k l, Theory.Character.IsVirtualCharacter (μ k l) := by
    intro k l
    exact Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
      (hmuIrr k l)
  have hNatSmulVirt : ∀ m : ℕ, ∀ χ : Section1.ClassFunction M,
      Theory.Character.IsVirtualCharacter χ →
        Theory.Character.IsVirtualCharacter ((m : ℂ) • χ) := by
    intro m χ hχ
    induction m with
    | zero =>
        have hzero : Theory.Character.IsVirtualCharacter
            (0 : Section1.ClassFunction M) := by
          simpa using Section3.isVirtualCharacter_sub
            Section3.isVirtualCharacter_principalCharacter
            Section3.isVirtualCharacter_principalCharacter
        simpa using hzero
    | succ m ihm =>
        simpa [Nat.cast_succ, add_smul] using
          Section2.isVirtualCharacter_add ihm hχ
  have hAlphaVirt : Theory.Character.IsVirtualCharacter α := by
    dsimp [α, Section10.alphaChar]
    rw [hδ]
    norm_num
    exact Section3.isVirtualCharacter_sub
      (Section3.isVirtualCharacter_sub (hmuVirt i j) (hmuVirt i j0))
      (hNatSmulVirt n ζ hζVirt)
  have hPhiVirt : Theory.Character.IsVirtualCharacter φ := by
    exact hTauVirt α hAlphaVirt hAlphaSupport
  have hPhiClass : Section1.IsClassFunction φ :=
    Section1.isVirtualCharacter_isClassFunction hPhiVirt
  have hAlphaClass : Section1.IsClassFunction α :=
    Section1.isVirtualCharacter_isClassFunction hAlphaVirt
  have hImageInj : Set.InjOn τ₁ (↑SHC : Set (Section1.ClassFunction M)) := by
    intro ξ hξ η hη hEq
    by_contra hne
    have hξIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotation hSHC hξ
    have hηIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ η p q
      h11 hNotation hSHC hη
    have hzero : Section1.scalarProduct M ξ η = 0 :=
      Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hξIrr hηIrr hne
    have hself : Section1.scalarProduct M η η = 1 :=
      Section10.scalarProduct_irreducible_self hηIrr
    have himage := hExt.1 ξ η (Section5.integerSpan_of_mem SHC hξ)
      (Section5.integerSpan_of_mem SHC hη)
    have himageSelf := hExt.1 η η (Section5.integerSpan_of_mem SHC hη)
      (Section5.integerSpan_of_mem SHC hη)
    rw [hEq, himageSelf, hself, hzero] at himage
    norm_num at himage
  have hImageSum : T = Finset.sum SHC (fun ξ => τ₁ ξ) := by
    dsimp [T]
    rw [Finset.sum_image]
    intro ξ hξ η hη hEq
    exact hImageInj hξ hη hEq
  have hScalarProductSumLeft :
      ∀ (E : Finset (Section1.ClassFunction M))
        (f : Section1.ClassFunction M → Section1.ClassFunction G)
        (ψ : Section1.ClassFunction G),
        Section1.scalarProduct G (Finset.sum E f) ψ =
          Finset.sum E (fun ξ => Section1.scalarProduct G (f ξ) ψ) := by
    intro E f ψ
    induction E using Finset.induction_on with
    | empty => simp [Section1.scalarProduct]
    | @insert ξ E hξE ih =>
        simp [Finset.sum_insert hξE, Section1.scalarProduct_add_left, ih]
  have hImagePair : ∀ ξ, ξ ∈ SHC → ∀ η, η ∈ SHC →
      Section1.scalarProduct G (τ₁ ξ) (τ₁ η) = if ξ = η then 1 else 0 := by
    intro ξ hξ η hη
    rw [hExt.1 ξ η (Section5.integerSpan_of_mem SHC hξ)
      (Section5.integerSpan_of_mem SHC hη)]
    split_ifs with hEq
    · subst η
      exact Section10.scalarProduct_irreducible_self
        (theorem_11_9_SHC_irreducible_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
          h11 hNotation hSHC hξ)
    · exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
        (theorem_11_9_SHC_irreducible_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
          h11 hNotation hSHC hξ)
        (theorem_11_9_SHC_irreducible_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ η p q
          h11 hNotation hSHC hη) hEq
  have hTpair : ∀ ξ, ξ ∈ SHC →
      Section1.scalarProduct G T (τ₁ ξ) = 1 := by
    intro ξ hξ
    rw [hImageSum, hScalarProductSumLeft]
    rw [Finset.sum_eq_single ξ]
    · simp [hImagePair ξ hξ ξ hξ]
    · intro η hη hηξ
      simp [hImagePair η hη ξ hξ, hηξ]
    · exact fun h => (h hξ).elim
  have hζImageSelf : Section1.scalarProduct G (τ₁ ζ) (τ₁ ζ) = 1 :=
    hImagePair ζ hζ ζ hζ |>.trans (ite_eq_left rfl)
  have hζT : Section1.scalarProduct G (τ₁ ζ) T = 1 := by
    have hstar := Section1.scalarProduct_star_swap (G := G) (τ₁ ζ) T
    simpa [hTpair ζ hζ] using hstar.symm
  have hTself : Section1.scalarProduct G T T = (SHC.card : ℂ) := by
    nth_rw 1 [hImageSum]
    rw [hScalarProductSumLeft]
    calc
      ∑ x ∈ SHC, Section1.scalarProduct G (τ₁ x) T =
          ∑ _x ∈ SHC, (1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro ξ hξ
            have hstar := Section1.scalarProduct_star_swap (G := G) (τ₁ ξ) T
            simpa [hTpair ξ hξ] using hstar.symm
      _ = (SHC.card : ℂ) := by simp
  have hxiDegree : ∀ ξ, ξ ∈ SHC → Section1.degree ξ = (q : ℂ) := by
    intro ξ hξ
    rw [theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ξ p q h11 hSHC hξ, hqW1]
  have hAlphaPair : ∀ ξ, ξ ∈ SHC →
      Section1.scalarProduct M α ξ = if ξ = ζ then -(n : ℂ) else 0 := by
    intro ξ hξ
    have hξIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotation hSHC hξ
    have hentry_ne : μ i j ≠ ξ := by
      intro hEq
      have hdeg := congrArg Section1.degree hEq
      rw [hmuDegree, hxiDegree ξ hξ] at hdeg
      exact (Nat.ne_of_gt hu_gt_q) (by exact_mod_cast hdeg)
    have hbase_ne : μ i j0 ≠ ξ := by
      intro hEq
      have hdeg := congrArg Section1.degree hEq
      rw [hbaseDegree, hxiDegree ξ hξ] at hdeg
      exact hqPrime.ne_one (by exact_mod_cast hdeg.symm)
    have hentryPair : Section1.scalarProduct M (μ i j) ξ = 0 :=
      Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hmuIrr i j) hξIrr hentry_ne
    have hbasePair : Section1.scalarProduct M (μ i j0) ξ = 0 :=
      Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hmuIrr i j0) hξIrr hbase_ne
    by_cases hξζ : ξ = ζ
    · subst ξ
      rw [ite_eq_left rfl]
      dsimp [α, Section10.alphaChar]
      rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_left_pf53,
        Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_left,
        hentryPair, hbasePair,
        Section10.scalarProduct_irreducible_self hζIrr, hδ]
      norm_num
    · rw [ite_eq_right hξζ]
      have hζPair : Section1.scalarProduct M ζ ξ = 0 :=
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr hξIrr (Ne.symm hξζ)
      dsimp [α, Section10.alphaChar]
      rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_left_pf53,
        Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_left,
        hentryPair, hbasePair, hζPair]
      ring
  have hXiClass : ∀ ξ, ξ ∈ SHC → Section1.IsClassFunction (ζ - ξ) := by
    intro ξ hξ
    exact Section1.isVirtualCharacter_isClassFunction
      (Section3.isVirtualCharacter_sub hζVirt
        (Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
          (theorem_11_9_SHC_irreducible_of_hypothesis
            M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
            h11 hNotation hSHC hξ)))
  have hXiSupport : ∀ ξ, ξ ∈ SHC →
      Section1.supportedOn (ζ - ξ)
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    intro ξ hξ
    have hdeg : Section1.degree (ζ - ξ) = 0 := by
      change Section1.degree ζ - Section1.degree ξ = 0
      rw [hζDegree, hxiDegree ξ hξ]
      ring
    have hξS : ξ ∈ S := ((hSHC.2 ξ).mp hξ).1
    have hξDerived :=
      Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
        h11.1 hξS
    exact
      Section10.supportedOn_primeDadeA0_of_supportedOn_derivedSubgroup_degree_zero
        hNotation
          (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
            h11.1 hNotation)
          (hXiClass ξ hξ)
          (Section5.supportedOn_sub hζDerived hξDerived) hdeg
  have hCorrectedCoeff : ∀ ξ, ξ ∈ SHC →
      Section1.scalarProduct G (φ + (n : ℂ) • τ₁ ζ) (τ₁ ξ) =
        Section1.scalarProduct G (φ + (n : ℂ) • τ₁ ζ) (τ₁ ζ) := by
    intro ξ hξ
    by_cases hξζ : ξ = ζ
    · subst ξ
      rfl
    · have hagree : τ₁ (ζ - ξ) = τ (ζ - ξ) :=
        Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
          hExt hζ hξ (by rw [hxiDegree ξ hξ, hζDegree])
      have hpair :
          Section1.scalarProduct G φ (τ₁ (ζ - ξ)) = -(n : ℂ) := by
        rw [hagree]
        change Section1.scalarProduct G (τ α) (τ (ζ - ξ)) = -(n : ℂ)
        rw [hTauIso α (ζ - ξ) hAlphaClass (hXiClass ξ hξ)
          hAlphaSupport (hXiSupport ξ hξ)]
        rw [Section5.scalarProduct_sub_right_pf53, hAlphaPair ζ hζ,
          hAlphaPair ξ hξ, ite_eq_left rfl, ite_eq_right hξζ]
        ring
      have hζξ : Section1.scalarProduct G (τ₁ ζ) (τ₁ ξ) = 0 := by
        simpa [Ne.symm hξζ] using hImagePair ζ hζ ξ hξ
      rw [map_sub, Section5.scalarProduct_sub_right_pf53] at hpair
      rw [Section1.scalarProduct_add_left, Section1.scalarProduct_add_left,
        Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_left,
        hζImageSelf, hζξ]
      linear_combination -hpair
  have hCorrectedVirt :
      Theory.Character.IsVirtualCharacter (φ + (n : ℂ) • τ₁ ζ) := by
    have hζImageVirt : Theory.Character.IsVirtualCharacter (τ₁ ζ) :=
      hExt.2.1 ζ (Section5.integerSpan_of_mem SHC hζ)
    exact Section2.isVirtualCharacter_add hPhiVirt
      (by
        have hNatSmulVirtG : ∀ m : ℕ, ∀ χ : Section1.ClassFunction G,
            Theory.Character.IsVirtualCharacter χ →
              Theory.Character.IsVirtualCharacter ((m : ℂ) • χ) := by
          intro m χ hχ
          induction m with
          | zero =>
              have hzero : Theory.Character.IsVirtualCharacter
                  (0 : Section1.ClassFunction G) := by
                simpa using Section3.isVirtualCharacter_sub
                  Section3.isVirtualCharacter_principalCharacter
                  Section3.isVirtualCharacter_principalCharacter
              simpa using hzero
          | succ m ihm =>
              simpa [Nat.cast_succ, add_smul] using
                Section2.isVirtualCharacter_add ihm hχ
        exact hNatSmulVirtG n (τ₁ ζ) hζImageVirt)
  rcases Section2.scalarProduct_isVirtualCharacter_eq_int hCorrectedVirt
      (hExt.2.1 ζ (Section5.integerSpan_of_mem SHC hζ)) with
    ⟨z, hz⟩
  let Y : Section1.ClassFunction G := (z : ℂ) • T - (n : ℂ) • τ₁ ζ
  let X : Section1.ClassFunction G := φ - Y
  have hCoeff : ∀ ξ, ξ ∈ SHC →
      Section1.scalarProduct G φ (τ₁ ξ) =
        (z : ℂ) - if ξ = ζ then (n : ℂ) else 0 := by
    intro ξ hξ
    have hc := hCorrectedCoeff ξ hξ
    rw [hz] at hc
    rw [Section1.scalarProduct_add_left, Section1.scalarProduct_smul_left] at hc
    by_cases hξζ : ξ = ζ
    · subst ξ
      simp only [ite_eq_left, hζImageSelf, mul_one] at hc ⊢
      linear_combination hc
    · have hζξ : Section1.scalarProduct G (τ₁ ζ) (τ₁ ξ) = 0 := by
        simpa [Ne.symm hξζ] using hImagePair ζ hζ ξ hξ
      simp [hξζ, hζξ] at hc ⊢
      exact hc
  have hXOrthSource : ∀ ξ, ξ ∈ SHC →
      Section1.scalarProduct G X (τ₁ ξ) = 0 := by
    intro ξ hξ
    dsimp [X, Y]
    rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_left_pf53,
      Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_left,
      hCoeff ξ hξ, hTpair ξ hξ]
    by_cases hξζ : ξ = ζ
    · subst ξ
      simp [hζImageSelf]
    · have hζξ : Section1.scalarProduct G (τ₁ ζ) (τ₁ ξ) = 0 := by
        simpa [Ne.symm hξζ] using hImagePair ζ hζ ξ hξ
      simp [hξζ, hζξ]
  have hXOrth : Section5.orthogonalToFinset (SHC.image τ₁) X := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨ξ, hξ, rfl⟩
    exact hXOrthSource ξ hξ
  have hSumSpan : Section5.integerSpan SHC (Finset.sum SHC fun ξ => ξ) := by
    let oneSHC : Section1.CoeffVector SHC := fun _ => 1
    refine ⟨oneSHC, ?_⟩
    ext g
    simp [Section1.evalCoeff, oneSHC]
    simpa using
      (Finset.sum_attach SHC fun ξ : Section1.ClassFunction M => ξ g).symm
  have hYVirt : Theory.Character.IsVirtualCharacter Y := by
    have hSourceSpan : Section5.integerSpan SHC
        ((z : ℂ) • (Finset.sum SHC fun ξ => ξ) - (n : ℂ) • ζ) := by
      exact Section5.integerSpan_sub
        (Section5.integerSpan_zsmul z hSumSpan)
        (Section5.integerSpan_zsmul (n : ℤ)
          (Section5.integerSpan_of_mem SHC hζ))
    have himage := hExt.2.1 _ hSourceSpan
    have hmap :
        τ₁ ((z : ℂ) • (Finset.sum SHC fun ξ => ξ) - (n : ℂ) • ζ) = Y := by
      dsimp [Y]
      rw [map_sub, map_smul, map_smul, map_sum, ← hImageSum]
    rwa [hmap] at himage
  have hXVirt : Theory.Character.IsVirtualCharacter X := by
    dsimp [X]
    exact Section3.isVirtualCharacter_sub hPhiVirt hYVirt
  have hYT : Section1.scalarProduct G Y T =
      (z : ℂ) * (SHC.card : ℂ) - (n : ℂ) := by
    dsimp [Y]
    rw [Section5.scalarProduct_sub_left_pf53, Section1.scalarProduct_smul_left,
      Section1.scalarProduct_smul_left, hTself, hζT]
    ring
  have hXY : Section1.scalarProduct G X Y = 0 := by
    dsimp [Y]
    rw [Section5.scalarProduct_sub_right_pf53, Section1.scalarProduct_smul_right,
      Section1.scalarProduct_smul_right]
    have hXT : Section1.scalarProduct G X T = 0 := by
      have hTX : Section1.scalarProduct G T X = 0 := by
        rw [hImageSum, hScalarProductSumLeft]
        exact Finset.sum_eq_zero (by
          intro ξ hξ
          simpa [Section1.scalarProduct_star_swap] using
            congrArg star (hXOrthSource ξ hξ))
      simpa [Section1.scalarProduct_star_swap] using congrArg star hTX
    rw [hXT, hXOrthSource ζ hζ]
    simp
  have hYX : Section1.scalarProduct G Y X = 0 := by
    simpa [Section1.scalarProduct_star_swap] using congrArg star hXY
  have hPhiDecomp : φ = X + Y := by
    dsimp [X]
    abel
  have hYNorm : Section5.cfNormSq Y =
      (n : ℝ) * (z : ℝ) * ((z : ℝ) - 2) + (n : ℝ) ^ 2 := by
    unfold Section5.cfNormSq
    dsimp [Y]
    rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
      Section5.scalarProduct_sub_right_pf53]
    repeat rw [Section1.scalarProduct_smul_left]
    repeat rw [Section1.scalarProduct_smul_right]
    rw [hTself, hTpair ζ hζ, hζT, hζImageSelf, ← hncard]
    norm_num [pow_two]
    ring
  have hAlphaSelf : Section1.scalarProduct M α α =
      (2 : ℂ) + (n : ℂ) ^ 2 := by
    have hmuSelf := Section10.scalarProduct_irreducible_self (hmuIrr i j)
    have hbaseSelf := Section10.scalarProduct_irreducible_self (hmuIrr i j0)
    have hζSelf := Section10.scalarProduct_irreducible_self hζIrr
    have hmuBase := Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
      (hmuIrr i j) (hmuIrr i j0) hmu_ne_base
    have hbaseMu : Section1.scalarProduct M (μ i j0) (μ i j) = 0 := by
      simpa [Section1.scalarProduct_star_swap] using congrArg star hmuBase
    have hmuZeta := Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
      (hmuIrr i j) hζIrr hmu_ne_zeta
    have hzetaMu : Section1.scalarProduct M ζ (μ i j) = 0 := by
      simpa [Section1.scalarProduct_star_swap] using congrArg star hmuZeta
    have hbaseZeta := Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
      (hmuIrr i j0) hζIrr hbase_ne_zeta
    have hzetaBase : Section1.scalarProduct M ζ (μ i j0) = 0 := by
      simpa [Section1.scalarProduct_star_swap] using congrArg star hbaseZeta
    dsimp [α, Section10.alphaChar]
    simp only [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
      Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_right,
      hmuSelf, hbaseSelf, hζSelf, hmuBase, hbaseMu, hmuZeta, hzetaMu,
      hbaseZeta, hzetaBase]
    rw [hδ]
    norm_num [pow_two]
  have hPhiNorm : Section5.cfNormSq φ = (2 : ℝ) + (n : ℝ) ^ 2 := by
    unfold Section5.cfNormSq
    dsimp [φ]
    rw [hTauIso α α hAlphaClass hAlphaClass hAlphaSupport hAlphaSupport,
      hAlphaSelf]
    norm_num [pow_two]
  have hNormDecomp : Section5.cfNormSq φ =
      Section5.cfNormSq X + Section5.cfNormSq Y := by
    rw [hPhiDecomp]
    exact Section5.cfNormSq_add_eq_add_of_orthogonal hXY hYX
  have hYLe : Section5.cfNormSq Y ≤ Section5.cfNormSq φ := by
    rw [hNormDecomp]
    exact le_add_of_nonneg_left (Section5.cfNormSq_nonneg X)
  have hpolyLe :
      (n : ℝ) * (z : ℝ) * ((z : ℝ) - 2) ≤ 2 := by
    rw [hYNorm, hPhiNorm] at hYLe
    nlinarith
  have hznonneg : 0 ≤ z := by
    by_contra hz
    have hzle : z ≤ -1 := by omega
    have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    have hzreal : (z : ℝ) ≤ -1 := by exact_mod_cast hzle
    have hzprod : (3 : ℝ) ≤ (z : ℝ) * ((z : ℝ) - 2) := by
      nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hzprod
      (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
    nlinarith
  have hzle : z ≤ 2 := by
    by_contra hz
    have hzge : 3 ≤ z := by omega
    have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    have hzreal : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzge
    have hzprod : (3 : ℝ) ≤ (z : ℝ) * ((z : ℝ) - 2) := by
      nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hzprod
      (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
    nlinarith
  let a : ℕ := z.toNat
  have haz : (a : ℤ) = z := by
    dsimp [a]
    exact Int.toNat_of_nonneg hznonneg
  have hale : a ≤ 2 := by omega
  have hEndpoint : (a = 0 ∨ a = 2) →
      X = σ (ω i j) - σ (ω i j0) := by
    intro ha
    have hYNormEndpoint : Section5.cfNormSq Y = (n : ℝ) ^ 2 := by
      rcases ha with ha | ha
      · have hz0 : z = 0 := by omega
        rw [hYNorm, hz0]
        ring
      · have hz2 : z = 2 := by omega
        rw [hYNorm, hz2]
        ring
    have hXNorm : Section5.cfNormSq X = 2 := by
      rw [hPhiNorm, hYNormEndpoint] at hNormDecomp
      nlinarith
    let e : I → J → Section1.ClassFunction G := fun r k => σ (ω r k)
    let Z : Section1.ClassFunction G := e i j - e i j0
    let c : I → J → ℂ := fun r k =>
      Section1.scalarProduct G X (e r k)
    let b : I → J → ℂ := fun r k =>
      Section1.scalarProduct G (X - Z) (e r k)
    have heOrth : ∀ r k s l,
        Section1.scalarProduct G (e r k) (e s l) =
          if (r, k) = (s, l) then (1 : ℂ) else 0 := by
      intro r k s l
      dsimp [e]
      exact
        Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
          hNotation r s k l
    have heVirt : ∀ r k, Theory.Character.IsVirtualCharacter (e r k) := by
      intro r k
      dsimp [e]
      exact hSigmaVirt (ω r k)
        (Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
          (hω.irreducible r k))
    let ePair : I × J → Section1.ClassFunction G := fun x => e x.1 x.2
    have hcCount : Section3.coefficientNonzeroCount c ≤ 2 := by
      have horthPair : ∀ x y : I × J,
          Section1.scalarProduct G (ePair x) (ePair y) =
            if x = y then (1 : ℂ) else 0 := by
        intro x y
        rcases x with ⟨r, k⟩
        rcases y with ⟨s, l⟩
        exact heOrth r k s l
      have hvirtPair : ∀ x : I × J,
          Theory.Character.IsVirtualCharacter (ePair x) := by
        intro x
        exact heVirt x.1 x.2
      have hcount :=
        Section10.finite_orthonormal_virtual_coeff_support_card_le_two_pf105
          ePair horthPair hvirtPair hXVirt hXNorm
      simpa [Section3.coefficientNonzeroCount, c, ePair] using hcount
    have hcNorm :
        (∑ x : I × J, Complex.normSq (c x.1 x.2)) ≤ 2 := by
      have horthPair : ∀ x y : I × J,
          Section1.scalarProduct G (ePair x) (ePair y) =
            if x = y then (1 : ℂ) else 0 := by
        intro x y
        rcases x with ⟨r, k⟩
        rcases y with ⟨s, l⟩
        exact heOrth r k s l
      simpa [c, ePair] using
        (Section10.finite_orthonormal_coeff_normSq_sum_le_two_pf105
          ePair horthPair hXNorm)
    have hZActive : Section1.scalarProduct G Z (e i j) = 1 := by
      have hne : (i, j0) ≠ (i, j) := by
        intro h; exact hj ((Prod.mk.inj h).2).symm
      dsimp [Z]
      rw [Section5.scalarProduct_sub_left_pf53, heOrth, heOrth]
      simp [hne]
    have hZBase : Section1.scalarProduct G Z (e i j0) = -1 := by
      have hne : (i, j) ≠ (i, j0) := by
        intro h; exact hj ((Prod.mk.inj h).2)
      dsimp [Z]
      rw [Section5.scalarProduct_sub_left_pf53, heOrth, heOrth]
      simp [hne]
    have hUpdateActive : c i j = b i j + 1 := by
      change Section1.scalarProduct G X (e i j) =
        Section1.scalarProduct G (X - Z) (e i j) + 1
      have hsplit := Section5.scalarProduct_sub_left_pf53 X Z (e i j)
      rw [hsplit, hZActive]
      ring
    have hUpdateBase : c i j0 = b i j0 - 1 := by
      change Section1.scalarProduct G X (e i j0) =
        Section1.scalarProduct G (X - Z) (e i j0) - 1
      have hsplit := Section5.scalarProduct_sub_left_pf53 X Z (e i j0)
      rw [hsplit, hZBase]
      ring
    have hUpdateOther : ∀ r k, (r, k) ≠ (i, j) → (r, k) ≠ (i, j0) →
        c r k = b r k := by
      intro r k hcell hcell0
      have hleft : Section1.scalarProduct G (e i j) (e r k) = 0 := by
        rw [heOrth]
        exact ite_eq_right (fun hEq => hcell hEq.symm)
      have hright : Section1.scalarProduct G (e i j0) (e r k) = 0 := by
        rw [heOrth]
        exact ite_eq_right (fun hEq => hcell0 hEq.symm)
      have hZrk : Section1.scalarProduct G Z (e r k) = 0 := by
        dsimp [Z]
        rw [Section5.scalarProduct_sub_left_pf53, hleft, hright]
        simp
      change Section1.scalarProduct G X (e r k) =
        Section1.scalarProduct G (X - Z) (e r k)
      have hsplit := Section5.scalarProduct_sub_left_pf53 X Z (e r k)
      rw [hsplit, hZrk]
      simp
    have hbCount : Section3.coefficientNonzeroCount b ≤ 4 := by
      apply Section3.coefficientNonzeroCount_le_four_of_two_cell_update_pf39
        c b
      · intro r k hbk
        by_cases hcell : (r, k) = (i, j)
        · exact Or.inr (Or.inl hcell)
        by_cases hcell0 : (r, k) = (i, j0)
        · exact Or.inr (Or.inr hcell0)
        left
        rw [hUpdateOther r k hcell hcell0]
        exact hbk
      · exact hcCount
    have h31Local :
        Section3.hypothesis_3_1_statement
          (W1.subgroupOf M) (W2.subgroupOf M) W :=
      (Section4.theorem_4_3_a
        (derivedSubgroup M) (W1.subgroupOf M) (W2.subgroupOf M) W h46.1).2
    have hI3 : 3 ≤ Fintype.card I := by
      rw [hω.card_left]
      exact Section3.natCard_left_ge_three_of_hypothesis_3_1 h31Local
    have hJ3 : 3 ≤ Fintype.card J := by
      rw [hω.card_right]
      exact Section3.natCard_right_ge_three_of_hypothesis_3_1 h31Local
    have hoddI : Odd (Fintype.card I) := by
      rw [hω.card_left]
      exact Section3.odd_natCard_left_of_hypothesis_3_1 h31Local
    have hoddJ : Odd (Fintype.card J) := by
      rw [hω.card_right]
      exact Section3.odd_natCard_right_of_hypothesis_3_1 h31Local
    have hcards_ne : Fintype.card I ≠ Fintype.card J := by
      intro hEq
      have hcop : Nat.Coprime (Fintype.card I) (Fintype.card J) := by
        simpa [hω.card_left, hω.card_right] using
          Section3.natCard_left_right_coprime_of_hypothesis_3_1 h31Local
      rw [hEq] at hcop
      have hgt : 1 < Fintype.card J := by omega
      exact (Nat.not_coprime_of_dvd_of_dvd hgt (dvd_refl _) (dvd_refl _)) hcop
    have hImageSigma : ∀ ξ, ξ ∈ SHC → ∀ r k,
        Section1.scalarProduct G (τ₁ ξ) (e r k) = 0 := by
      intro ξ hξ r k
      dsimp [e]
      exact theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁ ξ p q
        h11 hNotation hSHC hξ hExt r k
    have hTSigma : ∀ r k, Section1.scalarProduct G T (e r k) = 0 := by
      intro r k
      rw [hImageSum, hScalarProductSumLeft]
      exact Finset.sum_eq_zero (by
        intro ξ hξ
        exact hImageSigma ξ hξ r k)
    have hYSigma : ∀ r k, Section1.scalarProduct G Y (e r k) = 0 := by
      intro r k
      dsimp [Y]
      rw [Section5.scalarProduct_sub_left_pf53, Section1.scalarProduct_smul_left,
        Section1.scalarProduct_smul_left, hTSigma r k,
        hImageSigma ζ hζ r k]
      simp
    have hSign : ∀ k, (δSign k : ℂ) = 1 := by
      intro k
      by_cases hk : k = j0
      · subst k
        exact (Section4.proposition_4_4_base
          (W1 := W1.subgroupOf M)
          (W2 := W2.subgroupOf M)
          (W := W)
          (I := I)
          (J := J)
          (i0 := i0)
          (j0 := j0)
          (ω := ω)
          (σ := σM)
          (piChar := μ)
          (deltaSign := fun l => (δSign l : ℂ))
          hω h43b).1
      · rw [hUniform.2.2.2.2.2.2.2.1 k hk, hδ]
        norm_num
    have hMuOrth : ∀ r k s l,
        Section1.scalarProduct M (μ r k) (μ s l) =
          if (r, k) = (s, l) then (1 : ℂ) else 0 := by
      intro r k s l
      by_cases hEq : (r, k) = (s, l)
      · have hrs : r = s := congrArg Prod.fst hEq
        have hkl : k = l := congrArg Prod.snd hEq
        subst s
        subst l
        simp [Section10.scalarProduct_irreducible_self (hmuIrr r k)]
      · have hne : μ r k ≠ μ s l := h43b.2.2.2.1 (r, k) (s, l) hEq
        simp [hEq, Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
          (hmuIrr r k) (hmuIrr s l) hne]
    have hZetaMu : ∀ r k,
        Section1.scalarProduct M ζ (μ r k) = 0 := by
      intro r k
      have hne : ζ ≠ μ r k := by
        intro hEq
        have hdeg := congrArg Section1.degree hEq
        by_cases hk : k = j0
        · subst k
          rw [hζDegree,
            Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
              hNotation r] at hdeg
          exact hqPrime.ne_one (by exact_mod_cast hdeg)
        · rw [hζDegree, hUniform.2.2.2.2.2.2.1 r k hk, hdu] at hdeg
          exact (Nat.ne_of_lt hu_gt_q) (by exact_mod_cast hdeg)
      exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr (hmuIrr r k) hne
    have hMuClass : ∀ r k, Section1.IsClassFunction (μ r k) := by
      intro r k
      exact Section1.isVirtualCharacter_isClassFunction (hmuVirt r k)
    let B : I → J → Section1.ClassFunction M := fun r k =>
      (δSign k : ℂ) • μ r k - (δSign k : ℂ) • μ i0 k -
        μ r j0 + μ i0 j0
    let R : I → J → Section1.ClassFunction G := fun r k =>
      (e r k - e i0 k) - (e r j0 - e i0 j0)
    have hColumnDegree : ∀ r s k,
        Section1.degree (μ r k) = Section1.degree (μ s k) := by
      intro r s k
      by_cases hk : k = j0
      · subst k
        rw [Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
          hNotation r,
          Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
            hNotation s]
      · rw [hUniform.2.2.2.2.2.2.1 r k hk,
          hUniform.2.2.2.2.2.2.1 s k hk]
    have hBDegree : ∀ r k, Section1.degree (B r k) = 0 := by
      intro r k
      change
        (δSign k : ℂ) * Section1.degree (μ r k) -
            (δSign k : ℂ) * Section1.degree (μ i0 k) -
          Section1.degree (μ r j0) + Section1.degree (μ i0 j0) = 0
      rw [hColumnDegree r i0 k, hColumnDegree r i0 j0]
      ring
    have hBClass : ∀ r k, Section1.IsClassFunction (B r k) := by
      intro r k x g
      simp [B, hMuClass r k x g, hMuClass i0 k x g,
        hMuClass r j0 x g, hMuClass i0 j0 x g]
    have hBSupport : ∀ r k,
        Section1.supportedOn (B r k)
          (Section4Scratch.primeDadeA0Set
            (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
      intro r k
      simpa [B] using
        Section10.fourTenTerm_supportedOn_primeDadeA0_of_section10FourSixNotationSupportedData
          hNotation
            (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
              h11.1 hNotation)
          r k
    have hTauB : ∀ r k, τ (B r k) = R r k := by
      intro r k
      have h410 :=
        Section10.theorem_4_10_of_section10FourSixNotationSupportedData_local hNotation r k
      simpa [B, R, e] using h410
    have hSourcePair : ∀ r k,
        Section1.scalarProduct M α (B r k) =
          Section1.scalarProduct G Z (R r k) := by
      intro r k
      have hAlphaForm :
          α = μ i j + (-1 : ℂ) • μ i j0 + (-(n : ℂ)) • ζ := by
        ext x
        simp [α, Section10.alphaChar, hδ, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply]
        ring
      have hBForm :
          B r k = μ r k + (-1 : ℂ) • μ i0 k +
            (-1 : ℂ) • μ r j0 + μ i0 j0 := by
        ext x
        simp [B, hSign k]
        ring
      have hZForm : Z = e i j + (-1 : ℂ) • e i j0 := by
        ext x
        simp [Z]
        ring
      have hRForm :
          R r k = e r k + (-1 : ℂ) • e i0 k +
            (-1 : ℂ) • e r j0 + e i0 j0 := by
        ext x
        simp [R]
        ring
      rw [hAlphaForm, hBForm, hZForm, hRForm]
      simp only [Section1.scalarProduct_add_left,
        Section3.sp_add_right, Section1.scalarProduct_smul_left,
        Section1.scalarProduct_smul_right, hMuOrth, hZetaMu, heOrth]
      ring
    have hPhiR : ∀ r k,
        Section1.scalarProduct G φ (R r k) =
          Section1.scalarProduct G Z (R r k) := by
      intro r k
      calc
        Section1.scalarProduct G φ (R r k) =
            Section1.scalarProduct G (τ α) (τ (B r k)) := by
              dsimp [φ]
              rw [hTauB r k]
        _ = Section1.scalarProduct M α (B r k) :=
          hTauIso α (B r k) hAlphaClass (hBClass r k)
            hAlphaSupport (hBSupport r k)
        _ = Section1.scalarProduct G Z (R r k) := hSourcePair r k
    have hYR : ∀ r k, Section1.scalarProduct G Y (R r k) = 0 := by
      intro r k
      dsimp [R]
      rw [Section5.scalarProduct_sub_right_pf53, Section5.scalarProduct_sub_right_pf53,
        Section5.scalarProduct_sub_right_pf53, hYSigma r k, hYSigma i0 k,
        hYSigma r j0, hYSigma i0 j0]
      ring
    have hResidualBase : ∀ r k,
        Section1.scalarProduct G (X - Z) (R r k) = 0 := by
      intro r k
      have hXR : Section1.scalarProduct G X (R r k) =
          Section1.scalarProduct G Z (R r k) := by
        dsimp [X]
        rw [Section5.scalarProduct_sub_left_pf53, hPhiR r k, hYR r k]
        simp
      rw [Section5.scalarProduct_sub_left_pf53, hXR]
      simp
    have hBaseRelation : ∀ r k,
        b r k = b i0 k + b r j0 - b i0 j0 := by
      intro r k
      have hzero := hResidualBase r k
      change
        Section1.scalarProduct G (X - Z)
          ((e r k - e i0 k) - (e r j0 - e i0 j0)) = 0 at hzero
      rw [Section5.scalarProduct_sub_right_pf53, Section5.scalarProduct_sub_right_pf53,
        Section5.scalarProduct_sub_right_pf53] at hzero
      dsimp [b] at hzero ⊢
      rw [sub_eq_zero] at hzero
      linear_combination hzero
    have hRectangle : ∀ r s k l,
        b r k + b s l = b r l + b s k := by
      intro r s k l
      rw [hBaseRelation r k, hBaseRelation s l,
        hBaseRelation r l, hBaseRelation s k]
      ring
    have hShape :
        (∀ r k, b r k = 0) ∨
          (∃ t : ℂ, t ≠ 0 ∧ ∃ k : J,
            ∀ r l, b r l = if l = k then t else 0) ∨
          (∃ t : ℂ, t ≠ 0 ∧ ∃ r : I,
            ∀ s k, b s k = if s = r then t else 0) := by
      by_cases hltIJ : Fintype.card I < Fintype.card J
      · have hb_lt : Section3.coefficientNonzeroCount b < 2 * Fintype.card I := by
          omega
        exact Section3.coefficient_rectangle_small_shape b hRectangle hb_lt
          hoddI hoddJ hltIJ hI3
      · have hltJI : Fintype.card J < Fintype.card I := by omega
        let bT : J → I → ℂ := fun k r => b r k
        have hrectT : ∀ k l r s,
            bT k r + bT l s = bT k s + bT l r := by
          intro k l r s
          simpa [bT, add_comm, add_left_comm] using hRectangle r s k l
        have hcountT : Section3.coefficientNonzeroCount bT =
            Section3.coefficientNonzeroCount b := by
          simpa [bT] using Section3.coefficientNonzeroCount_swap b
        have hbT_lt : Section3.coefficientNonzeroCount bT <
            2 * Fintype.card J := by
          rw [hcountT]
          omega
        rcases Section3.coefficient_rectangle_small_shape bT hrectT hbT_lt
            hoddJ hoddI hltJI hJ3 with hzero | hshapeT
        · exact Or.inl (fun r k => hzero k r)
        · rcases hshapeT with hcolT | hrowT
          · rcases hcolT with ⟨t, ht, r, hcolT⟩
            exact Or.inr <| Or.inr ⟨t, ht, r, fun s k => hcolT k s⟩
          · rcases hrowT with ⟨t, ht, k, hrowT⟩
            exact Or.inr <| Or.inl ⟨t, ht, k, fun r l => hrowT l r⟩
    have hResidualEndpoints : b i j = 0 ∧ b i j0 = 0 := by
      simpa using
        (Section3.two_cell_update_base_row_vanish_of_small_shape_pf39
          c b hj (by norm_num : Complex.normSq (1 : ℂ) = 1)
          hI3 hJ3 hcCount hcNorm hShape hUpdateActive hUpdateBase hUpdateOther)
    have hSelfActive : Section1.scalarProduct G (e i j) (e i j) = 1 := by
      rw [heOrth]
      simp
    have hSelfBase : Section1.scalarProduct G (e i j0) (e i j0) = 1 := by
      rw [heOrth]
      simp
    have hActiveBase : Section1.scalarProduct G (e i j) (e i j0) = 0 := by
      rw [heOrth]
      simp [hj]
    have hBaseActive : Section1.scalarProduct G (e i j0) (e i j) = 0 := by
      have hj' : j0 ≠ j := fun hEq => hj hEq.symm
      rw [heOrth]
      simp [hj']
    have hFinal :=
      Section10.classFunction_eq_signed_sub_of_norm_two_and_residual_orthogonal_pf105
        (Y := X) (φ := e i j) (ψ := e i j0) (δ := (1 : ℤ))
        (by norm_num) hSelfActive hSelfBase hActiveBase hBaseActive hXNorm
        (by simpa [b, Z] using hResidualEndpoints.1)
        (by simpa [b, Z] using hResidualEndpoints.2)
    simpa [e] using hFinal
  refine ⟨X, a, ?_, hXOrth, hXVirt, hale, hEndpoint⟩
  dsimp [X, Y, φ]
  rw [← haz]
  norm_num
  abel

/-- The exact PF `(2.7)` transfer needed when a source-supported Dade
transform is paired with the principal character. -/
private theorem theorem_11_9_scalarProduct_dade_principal_eq_source
    {G : Type u}
    [Group G]
    [Finite G]
    (A : Set G)
    (L : Subgroup G)
    [Finite L]
    (H : G → Subgroup G)
    (τ : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (α : Section1.ClassFunction L) :
    (hA : Section2.Hypothesis2 A L H) →
      (∀ α : Section1.ClassFunction L,
        Section2.CFOn L A α →
          τ α = Section2.dadeTransform H hA.subset_L α) →
        Section2.CFOn L A α →
          Section1.scalarProduct G (τ α) (Section1.principalCharacter G) =
            Section1.scalarProduct L α (Section1.principalCharacter L) := by
  intro hA hτ hα
  classical
  have hclassG : Section1.IsClassFunction (Section1.principalCharacter G) := by
    intro x g
    simp [Section1.principalCharacter]
  have hconstant :
      Section2.constantOnDadeCosets A H (Section1.principalCharacter G) := by
    intro a h ha hh
    simp [Section1.principalCharacter]
  have h27 := Section2.proposition_2_7 A L H hA hA.subset_L α
    (Section1.principalCharacter G) hα hclassG
  have htransfer :=
    (h27 (Section1.principalCharacter L)
      (by
        intro x g
        simp [Section1.principalCharacter])
      (by
        intro a ha
        simp [Section2.dadeAveragingFunction, Section1.principalCharacter]
        have hcard_ne : ((Fintype.card (H a) : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        field_simp [hcard_ne]
        rw [← Nat.card_eq_fintype_card (α := H a)]
        exact_mod_cast
          (@Nat.card_eq_fintype_card
            (H (↑(⟨a, hA.subset_L a ha⟩ : L)))
            (Fintype.ofFinite (H (↑(⟨a, hA.subset_L a ha⟩ : L))))))).2
      hconstant
  rw [hτ α hα]
  have h_restrict : subgroupRestriction L (principalCharacter G) = principalCharacter (↥L) := by
    ext x; simp [subgroupRestriction, principalCharacter]
  simpa [h_restrict] using htransfer

set_option maxHeartbeats 2000000 in

private theorem theorem_11_8_5_scalarData_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q d n : ℕ)
    (δ : ℤ)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hζ : ζ ∈ SHC)
    (hUniform : Section10.uniformMuData W1 W2 j0 μ δSign d n δ)
    (hExt : Section7.isCoherentExtension SHC τ τ₁)
    (hδ : δ = 1)
    (hReality : theorem_11_8_3_realityData τ τ₁ μ
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0)
    (hbase :
      τ (Section10.muColumn μ j0 - ζ) =
        Finset.sum Finset.univ (fun i : I => σ (ω i j0)) - τ₁ ζ)
    {i : I}
    {j : J}
    (hi : i ≠ i0)
    (hj : j ≠ j0)
    {X : Section1.ClassFunction G}
    {a : ℕ}
    (hexp : theorem_11_8_2_expansionData (SHC.image τ₁) τ τ₁
      (Section10.alphaChar μ ζ n δ j0 i j) ζ X
      (σ (ω i j)) (σ (ω i j0)) a n) :
    theorem_11_8_5_scalarData a := by
  classical
  let α : Section1.ClassFunction M :=
    Section10.alphaChar μ ζ n δ j0 i j
  let φ : Section1.ClassFunction G := τ α
  let eta0 : Section1.ClassFunction G :=
    Finset.sum Finset.univ (fun r : I => σ (ω r j0))
  let T : Section1.ClassFunction G :=
    Finset.sum (SHC.image τ₁) (fun psi => psi)
  let Z : Section1.ClassFunction G := σ (ω i j) - σ (ω i j0)
  let beta : Section1.ClassFunction G :=
    φ - Z + (n : ℂ) • τ₁ ζ
  rcases hexp with ⟨hPhi, hXOrth, hXVirt, _haCases, hEndpoint⟩
  have hNotationAll := hNotation
  rcases hNotationAll with
    ⟨_MFsrc, _Ms, _Abook, A0book, _A1book, hSource,
      _hW, _hA0, _h46, hω, _hSigmaIso, hSigmaVirt, hSigmaPrincipal,
      _hSigmaAgree, _h45, _h48, _hTauA0, hFull⟩
  rcases hFull with
    ⟨σM, _xChar, _H_A, _H_A0, hSupported, _hGalois⟩
  rcases hSupported with
    ⟨h46, _hW2K, _h31, _hSigmaMIso, _hSigmaMVirt, _hSigmaMClass,
      _hSigmaMPrincipal, _h22A, hSupportedRest⟩
  rcases hSupportedRest with
    ⟨_hωFull, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyclic,
      _hTauA0Full, hTauIso, _hTauPunctured, hTauVirt, _hPF39⟩
  have h11Fields := h11
  rcases h11Fields with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H,
      _hH0normM, _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1,
      _hPDef, _hOdd, _h92⟩
  have hqPrime : Nat.Prime q :=
    (theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).2.1
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hMuIrr : ∀ r k,
      Section1.IsIrreducibleCharacterOnGroup (μ r k) :=
    Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData hNotation
  have hMuDistinct : ∀ x y : I × J, x ≠ y →
      μ x.1 x.2 ≠ μ y.1 y.2 := h43b.2.2.2.1
  have hBase := Section4.proposition_4_4_base
    (W1.subgroupOf M) (W2.subgroupOf M) W I J i0 j0 ω σM μ
      (fun k => (δSign k : ℂ)) _hωFull h43b
  have hBaseChar : μ i0 j0 = Section1.principalCharacter M := hBase.2
  have hPrincipalIrr :
      Section1.IsIrreducibleCharacterOnGroup
        (Section1.principalCharacter M) := by
    simpa only [hBaseChar] using hMuIrr i0 j0
  have hBaseDegree : ∀ r, Section1.degree (μ r j0) = 1 :=
    Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
      hNotation
  have hNatSmulVirtM : ∀ m : ℕ, ∀ chi : Section1.ClassFunction M,
        Theory.Character.IsVirtualCharacter chi →
          Theory.Character.IsVirtualCharacter ((m : ℂ) • chi) := by
    intro m chi hchi
    induction m with
    | zero =>
        have hzero : Theory.Character.IsVirtualCharacter
            (0 : Section1.ClassFunction M) := by
          simpa using Section3.isVirtualCharacter_sub
            Section3.isVirtualCharacter_principalCharacter
            Section3.isVirtualCharacter_principalCharacter
        simpa using hzero
    | succ m ihm =>
        simpa [Nat.cast_succ, add_smul] using
          Section2.isVirtualCharacter_add ihm hchi
  have hNatSmulVirtG : ∀ m : ℕ, ∀ chi : Section1.ClassFunction G,
        Theory.Character.IsVirtualCharacter chi →
          Theory.Character.IsVirtualCharacter ((m : ℂ) • chi) := by
    intro m chi hchi
    induction m with
    | zero =>
        have hzero : Theory.Character.IsVirtualCharacter
            (0 : Section1.ClassFunction G) := by
          simpa using Section3.isVirtualCharacter_sub
            Section3.isVirtualCharacter_principalCharacter
            Section3.isVirtualCharacter_principalCharacter
        simpa using hzero
    | succ m ihm =>
        simpa [Nat.cast_succ, add_smul] using
          Section2.isVirtualCharacter_add ihm hchi
  have hFinsetSumVirtM : ∀ s : Finset I,
      ∀ f : I → Section1.ClassFunction M,
        (∀ x ∈ s, Theory.Character.IsVirtualCharacter (f x)) →
          Theory.Character.IsVirtualCharacter (Finset.sum s f) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro f _hf
        have hzero : Theory.Character.IsVirtualCharacter
            (0 : Section1.ClassFunction M) := by
          simpa using Section3.isVirtualCharacter_sub
            Section3.isVirtualCharacter_principalCharacter
            Section3.isVirtualCharacter_principalCharacter
        simpa using hzero
    | @insert x s hxs ih =>
        intro f hf
        have hx : Theory.Character.IsVirtualCharacter (f x) :=
          hf x (Finset.mem_insert_self x s)
        have hs : Theory.Character.IsVirtualCharacter (Finset.sum s f) :=
          ih f (by
            intro y hy
            exact hf y (Finset.mem_insert_of_mem hy))
        simpa [Finset.sum_insert hxs] using
          Section2.isVirtualCharacter_add hx hs
  have hFinsetSumVirtG : ∀ s : Finset I,
      ∀ f : I → Section1.ClassFunction G,
        (∀ x ∈ s, Theory.Character.IsVirtualCharacter (f x)) →
          Theory.Character.IsVirtualCharacter (Finset.sum s f) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro f _hf
        have hzero : Theory.Character.IsVirtualCharacter
            (0 : Section1.ClassFunction G) := by
          simpa using Section3.isVirtualCharacter_sub
            Section3.isVirtualCharacter_principalCharacter
            Section3.isVirtualCharacter_principalCharacter
        simpa using hzero
    | @insert x s hxs ih =>
        intro f hf
        have hx : Theory.Character.IsVirtualCharacter (f x) :=
          hf x (Finset.mem_insert_self x s)
        have hs : Theory.Character.IsVirtualCharacter (Finset.sum s f) :=
          ih f (by
            intro y hy
            exact hf y (Finset.mem_insert_of_mem hy))
        simpa [Finset.sum_insert hxs] using
          Section2.isVirtualCharacter_add hx hs
  have hScalarSumLeftG : ∀ s : Finset (Section1.ClassFunction M),
      ∀ f : Section1.ClassFunction M → Section1.ClassFunction G,
        ∀ psi : Section1.ClassFunction G,
          Section1.scalarProduct G (Finset.sum s f) psi =
            Finset.sum s (fun x => Section1.scalarProduct G (f x) psi) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Section1.scalarProduct]
    | @insert x s hxs ih =>
        intro f psi
        simp [Finset.sum_insert hxs, Section1.scalarProduct_add_left, ih]
  have hScalarSumRightG : ∀ s : Finset (Section1.ClassFunction M),
      ∀ f : Section1.ClassFunction M → Section1.ClassFunction G,
        ∀ psi : Section1.ClassFunction G,
          Section1.scalarProduct G psi (Finset.sum s f) =
            Finset.sum s (fun x => Section1.scalarProduct G psi (f x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Section1.scalarProduct]
    | @insert x s hxs ih =>
        intro f psi
        simp [Finset.sum_insert hxs, Section3.sp_add_right, ih]
  have hMuVirt : ∀ r k, Theory.Character.IsVirtualCharacter (μ r k) := by
    intro r k
    exact Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
      (hMuIrr r k)
  have hζVirt : Theory.Character.IsVirtualCharacter ζ :=
    Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup hζIrr
  have hAlphaVirt : Theory.Character.IsVirtualCharacter α := by
    dsimp [α, Section10.alphaChar]
    rw [hδ]
    norm_num
    exact Section3.isVirtualCharacter_sub
      (Section3.isVirtualCharacter_sub (hMuVirt i j) (hMuVirt i j0))
      (hNatSmulVirtM n ζ hζVirt)
  have hAlphaClass : Section1.IsClassFunction α :=
    Section1.isVirtualCharacter_isClassFunction hAlphaVirt
  have hAlphaDegree : Section1.degree α = 0 := by
    have hdn := hUniform.2.2.2.2.2.2.2.2
    rw [hδ] at hdn
    have hdnNat : d = n * Nat.card W1 + 1 := by exact_mod_cast hdn
    have hmuOne : μ i j 1 = (d : ℂ) := by
      simpa [Section1.degree] using hUniform.2.2.2.2.2.2.1 i j hj
    have hbaseOne : μ i j0 1 = 1 := by
      simpa [Section1.degree] using hBaseDegree i
    have hζOne : ζ 1 = (Nat.card W1 : ℂ) := by
      simpa [Section1.degree] using hζDegree
    dsimp [α, Section10.alphaChar, Section1.degree]
    rw [hmuOne, hbaseOne, hζOne]
    norm_num [hδ, hdnNat, Nat.cast_add, Nat.cast_mul]
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζDerived :=
    Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
      h11.1 hζS
  have hDeltaSignJ : (δSign j : ℂ) = (δ : ℂ) := by
    exact_mod_cast hUniform.2.2.2.2.2.2.2.1 j hj
  have hAlphaSupport :
      Section1.supportedOn α
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    simpa [α] using
      Section10.alphaChar_supportedOn_primeDadeA0_of_bridge_data
        hNotation
          (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
            h11.1 hNotation)
          hζIrr hζDerived hAlphaDegree hDeltaSignJ
  have hMuColumnVirt :
      Theory.Character.IsVirtualCharacter (Section10.muColumn μ j0) := by
    simpa [Section10.muColumn] using
      (hFinsetSumVirtM (s := Finset.univ) (f := fun r : I => μ r j0)
        (by intro r _hr; exact hMuVirt r j0))
  have hPsiVirt : Theory.Character.IsVirtualCharacter
      (Section10.muColumn μ j0 - ζ) :=
    Section3.isVirtualCharacter_sub hMuColumnVirt hζVirt
  have hPsiClass : Section1.IsClassFunction
      (Section10.muColumn μ j0 - ζ) :=
    Section1.isVirtualCharacter_isClassFunction hPsiVirt
  have hMuColumnDegree :
      Section1.degree (Section10.muColumn μ j0) = (Nat.card W1 : ℂ) := by
    unfold Section10.muColumn Section1.degree
    rw [Finset.sum_apply]
    calc
      (∑ r : I, μ r j0 1) = (Fintype.card I : ℂ) := by
            simp_rw [show ∀ r : I, μ r j0 1 = 1 by
              intro r
              simpa [Section1.degree] using hBaseDegree r]
            simp
      _ = (Nat.card I : ℂ) := by rw [Nat.card_eq_fintype_card]
      _ = (Nat.card W1 : ℂ) := by rw [hUniform.1]
  have hPsiDegree :
      Section1.degree (Section10.muColumn μ j0 - ζ) = 0 := by
    change Section1.degree (Section10.muColumn μ j0) - Section1.degree ζ = 0
    rw [hMuColumnDegree, hζDegree]
    ring
  have hPsiSupport :
      Section1.supportedOn (Section10.muColumn μ j0 - ζ)
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    have hcolDerived :=
      Section10.muColumn_supportedOn_derived_of_section10FourSixNotationSupportedData
        hNotation j0
    exact
      Section10.supportedOn_primeDadeA0_of_supportedOn_derivedSubgroup_degree_zero
        hNotation
          (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
            h11.1 hNotation)
          hPsiClass (Section5.supportedOn_sub hcolDerived hζDerived)
          hPsiDegree
  have hAlphaForm :
      α = μ i j + (-1 : ℂ) • μ i j0 + (-(n : ℂ)) • ζ := by
    ext x
    simp [α, Section10.alphaChar, hδ, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply]
    ring
  have hζ_ne_mu : ∀ r k, ζ ≠ μ r k := by
    intro r k hEq
    have hdeg := congrArg Section1.degree hEq
    by_cases hk : k = j0
    · subst k
      rw [hζDegree, hBaseDegree r, ← hqW1] at hdeg
      exact hqPrime.ne_one (by exact_mod_cast hdeg)
    · have hdn := hUniform.2.2.2.2.2.2.2.2
      rw [hδ] at hdn
      have hdnNat : d = n * Nat.card W1 + 1 := by exact_mod_cast hdn
      have hnpos : 0 < n := hUniform.2.2.2.2.2.1
      have hW1pos : 0 < Nat.card W1 := by
        simpa [hqW1] using hqPrime.pos
      have hle : Nat.card W1 ≤ n * Nat.card W1 :=
        Nat.le_mul_of_pos_left (Nat.card W1) hnpos
      have hdgt : Nat.card W1 < d := by
        rw [hdnNat]
        omega
      rw [hζDegree, hUniform.2.2.2.2.2.2.1 r k hk] at hdeg
      exact (Nat.ne_of_lt hdgt) (by exact_mod_cast hdeg)
  have hζMu : ∀ r k, Section1.scalarProduct M ζ (μ r k) = 0 := by
    intro r k
    exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr (hMuIrr r k)
      (hζ_ne_mu r k)
  have hMuζ : ∀ r k, Section1.scalarProduct M (μ r k) ζ = 0 := by
    intro r k
    simpa [Section1.scalarProduct_star_swap] using
      congrArg star (hζMu r k)
  have hMuColumnFun :
      ((∑ r : I, μ r j0) : Section1.ClassFunction M) =
        fun x => ∑ r : I, μ r j0 x := by
    ext x
    simp
  have hColumnEntry :
      Section1.scalarProduct M (Section10.muColumn μ j0) (μ i j) = 0 := by
    unfold Section10.muColumn
    rw [hMuColumnFun, Section1.scalarProduct_fintype_sum_left]
    apply Finset.sum_eq_zero
    intro r _hr
    exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hMuIrr r j0) (hMuIrr i j)
      (hMuDistinct (r, j0) (i, j) (by
        intro hEq
        exact hj (congrArg Prod.snd hEq).symm))
  have hColumnBase :
      Section1.scalarProduct M (Section10.muColumn μ j0) (μ i j0) = 1 := by
    unfold Section10.muColumn
    rw [hMuColumnFun, Section1.scalarProduct_fintype_sum_left,
      Finset.sum_eq_single i]
    · exact Section10.scalarProduct_irreducible_self (hMuIrr i j0)
    · intro r _hr hri
      exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hMuIrr r j0) (hMuIrr i j0)
        (hMuDistinct (r, j0) (i, j0) (by
          intro hEq
          exact hri (congrArg Prod.fst hEq)))
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hColumnZeta :
      Section1.scalarProduct M (Section10.muColumn μ j0) ζ = 0 := by
    unfold Section10.muColumn
    rw [hMuColumnFun, Section1.scalarProduct_fintype_sum_left]
    exact Finset.sum_eq_zero (by intro r _hr; exact hMuζ r j0)
  have hζSelf : Section1.scalarProduct M ζ ζ = 1 :=
    Section10.scalarProduct_irreducible_self hζIrr
  have hSourcePair :
      Section1.scalarProduct M (Section10.muColumn μ j0 - ζ) α =
        -(1 : ℂ) + (n : ℂ) := by
    rw [hAlphaForm, Section5.scalarProduct_sub_left_pf53]
    simp_rw [Section3.sp_add_right,
      Section1.scalarProduct_smul_right]
    rw [hColumnEntry, hColumnBase,
      hColumnZeta, hζMu i j, hζMu i j0, hζSelf]
    simp
  have hPsiPhi :
      Section1.scalarProduct G (eta0 - τ₁ ζ) φ = -(1 : ℂ) + (n : ℂ) := by
    rw [← hbase]
    change Section1.scalarProduct G
        (τ (Section10.muColumn μ j0 - ζ)) (τ α) = _
    rw [hTauIso (Section10.muColumn μ j0 - ζ) α hPsiClass hAlphaClass
      hPsiSupport hAlphaSupport, hSourcePair]
  have hSigmaPair : ∀ r k s l,
      Section1.scalarProduct G (σ (ω r k)) (σ (ω s l)) =
        if (r, k) = (s, l) then 1 else 0 := by
    intro r k s l
    exact
      Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
        hNotation r s k l
  have hEtaFun : eta0 = fun g => ∑ r : I, σ (ω r j0) g := by
    ext g
    simp [eta0]
  have hEtaActive : Section1.scalarProduct G eta0 (σ (ω i j)) = 0 := by
    rw [hEtaFun, Section1.scalarProduct_fintype_sum_left]
    apply Finset.sum_eq_zero
    intro r _hr
    rw [hSigmaPair]
    exact ite_eq_right (by
      intro hEq
      exact hj (congrArg Prod.snd hEq).symm)
  have hEtaBase : Section1.scalarProduct G eta0 (σ (ω i j0)) = 1 := by
    rw [hEtaFun, Section1.scalarProduct_fintype_sum_left]
    calc
      (∑ r : I, Section1.scalarProduct G (σ (ω r j0)) (σ (ω i j0))) =
          ∑ r : I, if r = i then (1 : ℂ) else 0 := by
            apply Finset.sum_congr rfl
            intro r _hr
            rw [hSigmaPair]
            by_cases hri : r = i
            · subst r
              simp
            · simp [hri]
      _ = 1 := by simp
  have hEtaZ : Section1.scalarProduct G eta0 Z = -1 := by
    dsimp [Z]
    rw [Section5.scalarProduct_sub_right_pf53, hEtaActive, hEtaBase]
    ring
  have hTauZetaSigma : ∀ r k,
      Section1.scalarProduct G (τ₁ ζ) (σ (ω r k)) = 0 := by
    intro r k
    exact theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁ ζ p q
      h11 hNotation hSHC hζ hExt r k
  have hTauZetaEta : Section1.scalarProduct G (τ₁ ζ) eta0 = 0 := by
    rw [hEtaFun, Section1.scalarProduct_fintype_sum_right]
    exact Finset.sum_eq_zero (by intro r _hr; exact hTauZetaSigma r j0)
  have hEtaTauZeta : Section1.scalarProduct G eta0 (τ₁ ζ) = 0 := by
    have hstar := Section1.scalarProduct_star_swap (G := G) eta0 (τ₁ ζ)
    simpa [hTauZetaEta] using hstar.symm
  have hTauZetaZ : Section1.scalarProduct G (τ₁ ζ) Z = 0 := by
    dsimp [Z]
    rw [Section5.scalarProduct_sub_right_pf53, hTauZetaSigma i j,
      hTauZetaSigma i j0]
    ring
  have hImageInj : Set.InjOn τ₁
      (↑SHC : Set (Section1.ClassFunction M)) := by
    intro xi hxi eta heta hEq
    by_contra hne
    have hxiIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ xi p q
      h11 hNotation hSHC hxi
    have hetaIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ eta p q
      h11 hNotation hSHC heta
    have hzero : Section1.scalarProduct M xi eta = 0 :=
      Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hxiIrr hetaIrr hne
    have hself : Section1.scalarProduct M eta eta = 1 :=
      Section10.scalarProduct_irreducible_self hetaIrr
    have himage := hExt.1 xi eta (Section5.integerSpan_of_mem SHC hxi)
      (Section5.integerSpan_of_mem SHC heta)
    have himageSelf := hExt.1 eta eta (Section5.integerSpan_of_mem SHC heta)
      (Section5.integerSpan_of_mem SHC heta)
    rw [hEq, himageSelf, hself, hzero] at himage
    norm_num at himage
  have hImageSum : T = Finset.sum SHC (fun xi => τ₁ xi) := by
    dsimp [T]
    rw [Finset.sum_image]
    intro xi hxi eta heta hEq
    exact hImageInj hxi heta hEq
  have hTauPair : ∀ xi, xi ∈ SHC →
      Section1.scalarProduct G (τ₁ xi) (τ₁ ζ) =
        if xi = ζ then 1 else 0 := by
    intro xi hxi
    rw [hExt.1 xi ζ (Section5.integerSpan_of_mem SHC hxi)
      (Section5.integerSpan_of_mem SHC hζ)]
    by_cases hEq : xi = ζ
    · subst xi
      simp [Section10.scalarProduct_irreducible_self hζIrr]
    · simp [hEq, Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
        (theorem_11_9_SHC_irreducible_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ xi p q
          h11 hNotation hSHC hxi) hζIrr hEq]
  have hTZeta : Section1.scalarProduct G T (τ₁ ζ) = 1 := by
    rw [hImageSum, hScalarSumLeftG, Finset.sum_eq_single ζ]
    · simp [hTauPair ζ hζ]
    · intro xi hxi hxiζ
      simp [hTauPair xi hxi, hxiζ]
    · exact fun h => (h hζ).elim
  have hZetaT : Section1.scalarProduct G (τ₁ ζ) T = 1 := by
    have hstar := Section1.scalarProduct_star_swap (G := G) (τ₁ ζ) T
    simpa [hTZeta] using hstar.symm
  have hXTauZeta : Section1.scalarProduct G X (τ₁ ζ) = 0 :=
    hXOrth (Finset.mem_image.mpr ⟨ζ, hζ, rfl⟩)
  have hTauZetaX : Section1.scalarProduct G (τ₁ ζ) X = 0 := by
    have hstar := Section1.scalarProduct_star_swap (G := G) (τ₁ ζ) X
    simpa [hXTauZeta] using hstar.symm
  have hBetaFormula : beta = X - Z + (a : ℂ) • T := by
    dsimp [beta, φ]
    rw [hPhi]
    abel
  have hTauZetaBeta :
      Section1.scalarProduct G (τ₁ ζ) beta = (a : ℂ) := by
    rw [hBetaFormula, Section3.sp_add_right,
      Section5.scalarProduct_sub_right_pf53, Section1.scalarProduct_smul_right,
      hTauZetaX, hTauZetaZ, hZetaT]
    simp
  have hPhiBeta : φ = beta + Z - (n : ℂ) • τ₁ ζ := by
    dsimp [beta]
    abel
  have hEtaPhi :
      Section1.scalarProduct G eta0 φ =
        Section1.scalarProduct G eta0 beta - 1 := by
    change Section1.scalarProduct G eta0 φ =
      Section1.scalarProduct G eta0 (φ - Z + (n : ℂ) • τ₁ ζ) - 1
    rw [Section3.sp_add_right, Section5.scalarProduct_sub_right_pf53,
      Section1.scalarProduct_smul_right, hEtaZ, hEtaTauZeta]
    simp
  have hTauZetaPhi :
      Section1.scalarProduct G (τ₁ ζ) φ = (a : ℂ) - (n : ℂ) := by
    rw [hPhiBeta, Section5.scalarProduct_sub_right_pf53,
      Section3.sp_add_right, Section1.scalarProduct_smul_right,
      hTauZetaBeta, hTauZetaZ]
    have hTauSelf : Section1.scalarProduct G (τ₁ ζ) (τ₁ ζ) = 1 := by
      rw [hExt.1 ζ ζ (Section5.integerSpan_of_mem SHC hζ)
        (Section5.integerSpan_of_mem SHC hζ), hζSelf]
    rw [hTauSelf]
    simp
  have hPairExpansion :
      Section1.scalarProduct G (eta0 - τ₁ ζ) φ =
        Section1.scalarProduct G eta0 beta - 1 - (a : ℂ) + (n : ℂ) := by
    rw [Section5.scalarProduct_sub_left_pf53, hEtaPhi, hTauZetaPhi]
    ring
  have hEtaBeta : Section1.scalarProduct G eta0 beta = (a : ℂ) := by
    rw [hPairExpansion] at hPsiPhi
    linear_combination hPsiPhi
  have hAlphaCFOn : Section2.CFOn M A0book α := by
    dsimp [α]
    exact Section10.alphaChar_CFOn_source_A0book_of_supported
      h11.1 hNotation hSource hζS hζIrr hζDegree hUniform hδ hj
  rcases hSource with
    ⟨_hApre, _hA0sub, _hNotationSource, H_A0, hA0M, hTauSource⟩
  have hPhiPrincipal :
      Section1.scalarProduct G φ (Section1.principalCharacter G) = 0 := by
    have hTransfer := theorem_11_9_scalarProduct_dade_principal_eq_source
      A0book M H_A0 τ α hA0M hTauSource hAlphaCFOn
    have hMuEntryNePrincipal : μ i j ≠ Section1.principalCharacter M := by
      rw [← hBaseChar]
      exact hMuDistinct (i, j) (i0, j0) (by
        intro hEq
        exact hi (congrArg Prod.fst hEq))
    have hMuBaseNePrincipal : μ i j0 ≠ Section1.principalCharacter M := by
      rw [← hBaseChar]
      exact hMuDistinct (i, j0) (i0, j0) (by
        intro hEq
        exact hi (congrArg Prod.fst hEq))
    have hζNePrincipal : ζ ≠ Section1.principalCharacter M := by
      intro hEq
      have hdeg := congrArg Section1.degree hEq
      have hPrincipalDegree :
          Section1.degree (Section1.principalCharacter M) = 1 := rfl
      rw [hζDegree, hPrincipalDegree, ← hqW1] at hdeg
      exact hqPrime.ne_one (by exact_mod_cast hdeg)
    have hAlphaPrincipal :
        Section1.scalarProduct M α (Section1.principalCharacter M) = 0 := by
      rw [hAlphaForm, Section1.scalarProduct_add_left,
        Section1.scalarProduct_add_left, Section1.scalarProduct_smul_left,
        Section1.scalarProduct_smul_left,
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hMuIrr i j) hPrincipalIrr
          hMuEntryNePrincipal,
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hMuIrr i j0) hPrincipalIrr
          hMuBaseNePrincipal,
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr hPrincipalIrr
          hζNePrincipal]
      ring
    dsimp [φ]
    rw [hTransfer, hAlphaPrincipal]
  have hPrincipalSigma :
      σ (ω i0 j0) = Section1.principalCharacter G := by
    rw [hω.principal, hSigmaPrincipal]
  have hZPrincipal :
      Section1.scalarProduct G Z (Section1.principalCharacter G) = 0 := by
    have hij : (i, j) ≠ (i0, j0) := by
      intro hEq
      exact hi (congrArg Prod.fst hEq)
    have hi0 : (i, j0) ≠ (i0, j0) := by
      intro hEq
      exact hi (congrArg Prod.fst hEq)
    dsimp [Z]
    rw [← hPrincipalSigma, Section5.scalarProduct_sub_left_pf53,
      hSigmaPair, hSigmaPair]
    simp [hij, hi0]
  have hTauZetaPrincipal :
      Section1.scalarProduct G (τ₁ ζ) (Section1.principalCharacter G) = 0 := by
    rw [← hPrincipalSigma]
    exact hTauZetaSigma i0 j0
  have hBetaPrincipal :
      Section1.scalarProduct G beta (Section1.principalCharacter G) = 0 := by
    dsimp [beta]
    rw [Section1.scalarProduct_add_left, Section5.scalarProduct_sub_left_pf53,
      Section1.scalarProduct_smul_left, hPhiPrincipal, hZPrincipal,
      hTauZetaPrincipal]
    ring
  have hPhiVirt : Theory.Character.IsVirtualCharacter φ :=
    hTauVirt α hAlphaVirt hAlphaSupport
  have hZVirt : Theory.Character.IsVirtualCharacter Z := by
    exact Section3.isVirtualCharacter_sub
      (hSigmaVirt (ω i j)
        (Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
          (hω.irreducible i j)))
      (hSigmaVirt (ω i j0)
        (Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
          (hω.irreducible i j0)))
  have hTauZetaVirt : Theory.Character.IsVirtualCharacter (τ₁ ζ) :=
    hExt.2.1 ζ (Section5.integerSpan_of_mem SHC hζ)
  have hBetaVirt : Theory.Character.IsVirtualCharacter beta := by
    dsimp [beta]
    exact Section2.isVirtualCharacter_add
      (Section3.isVirtualCharacter_sub hPhiVirt hZVirt)
      (hNatSmulVirtG n (τ₁ ζ) hTauZetaVirt)
  have hBetaReal : beta = Section1.conjugateCharacter beta := by
    simpa [beta, φ, Z] using (hReality i j hj).symm
  have hEtaVirt : Theory.Character.IsVirtualCharacter eta0 := by
    dsimp [eta0]
    exact hFinsetSumVirtG (s := Finset.univ)
      (f := fun r : I => σ (ω r j0)) (by
        intro r _hr
        exact hSigmaVirt (ω r j0)
          (Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
            (hω.irreducible r j0)))
  have hConjIndexExists : ∀ r : I, ∃ s : I,
      Section1.conjugateCharacter (ω r j0) = ω s j0 := by
    intro r
    have hbarIrr := Section1.isIrreducibleCharacterOnGroup_conjugateCharacter
      (hω.irreducible r j0)
    have hbarKer :=
      Section6.subgroupInKernel'_conjugateCharacter (ω r j0)
        (hω.left_kernel r)
    rcases (hω.left_kernel_exact _ hbarIrr).mp hbarKer with ⟨s, hs⟩
    exact ⟨s, hs⟩
  let conjIndex : I → I := fun r => Classical.choose (hConjIndexExists r)
  have hConjIndex : ∀ r : I,
      Section1.conjugateCharacter (ω r j0) = ω (conjIndex r) j0 := by
    intro r
    exact Classical.choose_spec (hConjIndexExists r)
  have hConjIndexInvolutive : Function.Involutive conjIndex := by
    intro r
    have hEq : ω r j0 = ω (conjIndex (conjIndex r)) j0 := by
      calc
        ω r j0 = Section1.conjugateCharacter
            (Section1.conjugateCharacter (ω r j0)) := by
              ext w
              simp [Section1.conjugateCharacter]
        _ = Section1.conjugateCharacter (ω (conjIndex r) j0) := by
              rw [hConjIndex r]
        _ = ω (conjIndex (conjIndex r)) j0 := hConjIndex (conjIndex r)
    exact (hω.pairwise_eq hEq).1.symm
  let conjEquiv : I ≃ I :=
    { toFun := conjIndex
      invFun := conjIndex
      left_inv := hConjIndexInvolutive
      right_inv := hConjIndexInvolutive }
  have hSigmaConjugate :=
    Section10.ambientRelativePF39ConjugateData_of_section10FourSixNotationSupportedData
      hNotation
  have hConjImage : ∀ r : I,
      Section1.conjugateCharacter (σ (ω r j0)) =
        σ (ω (conjIndex r) j0) := by
    intro r
    calc
      Section1.conjugateCharacter (σ (ω r j0)) =
          σ (Section1.conjugateCharacter (ω r j0)) :=
        (hSigmaConjugate (ω r j0) (hω.irreducible r j0)).symm
      _ = σ (ω (conjIndex r) j0) := by rw [hConjIndex r]
  have hEtaReal : eta0 = Section1.conjugateCharacter eta0 := by
    symm
    ext g
    change star ((∑ r : I, σ (ω r j0)) g) =
      (∑ r : I, σ (ω r j0)) g
    simp only [Finset.sum_apply, star_sum]
    calc
      ∑ r : I, star (σ (ω r j0) g) =
          ∑ r : I, σ (ω (conjIndex r) j0) g := by
            apply Finset.sum_congr rfl
            intro r _hr
            exact congrFun (hConjImage r) g
      _ = ∑ r : I, σ (ω r j0) g := by
            exact Fintype.sum_equiv conjEquiv
              (fun r : I => σ (ω (conjIndex r) j0) g)
              (fun r : I => σ (ω r j0) g) (fun _r => rfl)
  have hBetaEta : Section1.scalarProduct G beta eta0 = (a : ℂ) := by
    have hstar := Section1.scalarProduct_star_swap (G := G) beta eta0
    simpa [hEtaBeta] using hstar.symm
  rcases Section5.real_virtual_principal_orthogonal_scalarProduct_even
      IsMinCE.odd_order hBetaVirt hBetaReal hBetaPrincipal hEtaVirt hEtaReal with
    ⟨m, hm⟩
  have haComplex : (a : ℂ) = ((2 * m : ℤ) : ℂ) := by
    calc
      (a : ℂ) = Section1.scalarProduct G beta eta0 := hBetaEta.symm
      _ = ((2 * m : ℤ) : ℂ) := hm
  have haInt : (a : ℤ) = 2 * m := by exact_mod_cast haComplex
  have hmNonneg : 0 ≤ m := by omega
  have haEven : Even a := by
    refine ⟨m.toNat, ?_⟩
    have hmToNat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmNonneg
    omega
  have hEtaImage : ∀ xi, xi ∈ SHC →
      Section1.scalarProduct G eta0 (τ₁ xi) = 0 := by
    intro xi hxi
    have hTauEta : Section1.scalarProduct G (τ₁ xi) eta0 = 0 := by
      rw [hEtaFun, Section1.scalarProduct_fintype_sum_right]
      exact Finset.sum_eq_zero (by
        intro r _hr
        exact theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁
          xi p q h11 hNotation hSHC hxi hExt r j0)
    have hstar := Section1.scalarProduct_star_swap (G := G) eta0 (τ₁ xi)
    simpa [hTauEta] using hstar.symm
  have hEtaT : Section1.scalarProduct G eta0 T = 0 := by
    rw [hImageSum, hScalarSumRightG]
    exact Finset.sum_eq_zero (by intro xi hxi; exact hEtaImage xi hxi)
  have haNeTwo : a ≠ 2 := by
    intro ha2
    have hXEq : X = Z := hEndpoint (Or.inr ha2)
    have hBetaTwo : beta = (2 : ℂ) • T := by
      rw [hBetaFormula, hXEq, ha2]
      norm_num
    have hzero : Section1.scalarProduct G eta0 beta = 0 := by
      rw [hBetaTwo, Section1.scalarProduct_smul_right, hEtaT]
      simp
    rw [hEtaBeta, ha2] at hzero
    norm_num at hzero
  exact ⟨haEven, haNeTwo⟩

set_option maxHeartbeats 2000000 in
/-- Remaining source payload for public `(11.8)`.

This is the explicit source-proof gap left after the initial `(11.2)` setup
has been derived: PF `(9.8)`/`(9.9)` counts, the projection/scalar source
steps, the `S(C) \ S(HC)` coherent extension, non-base column membership, and
the final coherence transfer from the assumed orthogonality. -/
private theorem theorem_11_8_source_payload_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              ∀ (d n u : ℕ) (δ : ℤ),
                Section10.uniformMuData W1 W2 j0 μ δSign d n δ →
                  u = Nat.card U / Nat.card C →
                    ∀ S1τ : Finset (Section1.ClassFunction G),
                      ∀ τ₁ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
                        transformedSubfamily SHC S1τ τ₁ →
                          Section7.isCoherentExtension SHC τ τ₁ →
                            ∀ SC S2 : Finset (Section1.ClassFunction M),
                              section11Subfamily C S SC →
                                (∀ χ : Section1.ClassFunction M,
                                  χ ∈ S2 ↔ χ ∈ SC ∧ χ ∉ SHC) →
                                  SC = SHC ∪ S2 →
                                    theorem_11_8_1_characterCountData SHC j0 μ q u ∧
                                    (Section5.orthogonalToFinset R
                                        (τ (Section10.muColumn μ j0 - ζ) -
                                          Finset.sum Finset.univ
                                            (fun i : I => σ (ω i j0))) →
                                    ∃ τ₁' :
                                          Section1.ClassFunction M →ₗ[ℂ]
                                            Section1.ClassFunction G,
                                      Section7.isCoherentExtension SHC τ τ₁' ∧
                                      theorem_11_8_3_realityData τ τ₁' μ
                                        (fun i j => σ (ω i j))
                                        (fun i => σ (ω i j0))
                                        ζ n δ j0 ∧
                                      τ (Section10.muColumn μ j0 - ζ) =
                                        Finset.sum Finset.univ
                                            (fun i : I => σ (ω i j0)) -
                                          τ₁' ζ ∧
                                      (∀ i j, j ≠ j0 →
                                        ∃ X : Section1.ClassFunction G, ∃ a : ℕ,
                                          theorem_11_8_2_projectionData
                                            (SHC.image τ₁') τ τ₁'
                                            (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                                            (σ (ω i j)) (σ (ω i j0)) a n) ∧
                                      (∀ i j, i ≠ i0 → j ≠ j0 →
                                        ∀ X : Section1.ClassFunction G, ∀ a : ℕ,
                                          theorem_11_8_2_expansionData
                                            (SHC.image τ₁') τ τ₁'
                                            (Section10.alphaChar μ ζ n δ j0 i j) ζ X
                                            (σ (ω i j)) (σ (ω i j0)) a n →
                                            theorem_11_8_5_scalarData a) ∧
                                      ∃ S2τ : Finset (Section1.ClassFunction G),
                                        ∃ τ₂ :
                                            Section1.ClassFunction M →ₗ[ℂ]
                                              Section1.ClassFunction G,
                                          transformedSubfamily S2 S2τ τ₂ ∧
                                            Section5.orthogonalFinsets
                                              (SHC.image τ₁') S2τ ∧
                                            Section6.coherentFamily S2 τ ∧
                                            (∀ j, j ≠ j0 →
                                              Section10.muColumn μ j ∈ S2) ∧
                                            (∀ j, j ≠ j0 →
                                              τ₂ (Section10.muColumn μ j) =
                                                Finset.sum Finset.univ
                                                  (fun i : I => σ (ω i j))) ∧
                                            Section6.coherentFamily SC τ) := by
  intro h11 hNotation hSHC hζ hR d n u δ hUniform hu S1τ τ₁
    hTrans1 hExt SC S2 hSCsub hS2 hSCeq
  have hCount : theorem_11_8_1_characterCountData SHC j0 μ q u :=
    theorem_11_8_1_characterCountData_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ p q u
      h11 hNotation hSHC hu
  refine ⟨hCount, ?_⟩
  intro hOrth
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  rcases theorem_11_8_exists_residual_decomposition_of_orthogonality
      M MF H U C H0 W1 W2 W A A0 S R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hR hζS hζIrr hζDegree hOrth with
    ⟨χ, hχDecomposition, hχSigned⟩
  have hτ₁Signed :
      ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC →
        Section3.IsSignedIrreducibleCharacter (τ₁ ξ) := by
    intro ξ hξ
    exact theorem_11_8_coherentExtension_image_signed SHC τ τ₁ ξ hξ
      (theorem_11_9_SHC_irreducible_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
        h11 hNotation hSHC hξ)
      hExt
  have hSHCConjugateClosed :
      ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC →
        Section1.conjugateCharacter ξ ∈ SHC := by
    intro ξ hξ
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ξ hξ
  have hSHCNonreal :
      ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC →
        ξ ≠ Section1.conjugateCharacter ξ := by
    intro ξ hξ
    have hξS : ξ ∈ S := theorem_11_8_SHC_subset_S hSHC hξ
    exact (Section10.hypothesis_5_2_a_of_hypothesis_10_1_supported_data
      h11.1 ⟨ξ, hξS⟩).2
  have hτ₁Orth :
      ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC → ∀ i j,
        Section1.scalarProduct G (τ₁ ξ) (σ (ω i j)) = 0 := by
    intro ξ hξ i j
    exact theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁ ξ p q
      h11 hNotation hSHC hξ hExt i j
  have hDchiChoice :
      ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC → ξ ≠ ζ →
        χ = τ₁ ζ ∨ χ = -τ₁ ξ := by
    intro ξ hξ hξζ
    have hξDegree : Section1.degree ξ = (Nat.card W1 : ℂ) :=
      theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
        M MF H U C H0 W1 W2 S SHC τ ξ p q h11 hSHC hξ
    have hagree : τ₁ (ζ - ξ) = τ (ζ - ξ) :=
      Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
        hExt hζ hξ (hζDegree.trans hξDegree.symm)
    have hdiff : τ₁ ζ - τ₁ ξ = τ (ζ - ξ) := by
      simpa only [map_sub] using hagree
    have hsum_fun :
        (∑ i : I, σ (ω i j0)) = fun g => ∑ i : I, σ (ω i j0) g := by
      ext g
      simp
    have hsum :
        Section1.scalarProduct G (τ₁ ζ - τ₁ ξ)
          (∑ i : I, σ (ω i j0)) = 0 := by
      rw [hsum_fun, Section1.scalarProduct_fintype_sum_right]
      apply Finset.sum_eq_zero
      intro i _hi
      rw [Section5.scalarProduct_sub_left_pf53, hτ₁Orth ζ hζ i j0,
        hτ₁Orth ξ hξ i j0]
      ring
    have hχEq :
        χ = (∑ i : I, σ (ω i j0)) -
          τ (Section10.muColumn μ j0 - ζ) := by
      rw [hχDecomposition.1]
      abel
    have hsource :
        Section1.scalarProduct G (τ (ζ - ξ))
            (τ (Section10.muColumn μ j0 - ζ)) = -1 :=
      theorem_11_8_tau_SHC_gap_muColumn_gap_scalarProduct_eq_neg_one
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ ξ p q
        h11 hNotation hSHC hζ hξ hξζ
    have hsp :
        Section1.scalarProduct G (τ₁ ζ - τ₁ ξ) χ = 1 := by
      rw [hχEq, Section5.scalarProduct_sub_right_pf53, hsum, hdiff, hsource]
      ring
    exact signedIrreducible_eq_left_or_neg_right_of_sub_scalarProduct_eq_one
      (τ₁ ζ) (τ₁ ξ) χ (hτ₁Signed ζ hζ) (hτ₁Signed ξ hξ) hχSigned hsp
  have hDchi :
      χ ≠ τ₁ ζ →
        ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC → ξ ≠ ζ → χ = -τ₁ ξ := by
    intro hχζ ξ hξ hξζ
    rcases hDchiChoice ξ hξ hξζ with hEq | hEq
    · exact False.elim (hχζ hEq)
    · exact hEq
  let ζbar : Section1.ClassFunction M := Section1.conjugateCharacter ζ
  have hζbar : ζbar ∈ SHC := by
    dsimp [ζbar]
    exact hSHCConjugateClosed ζ hζ
  have hζbar_ne : ζbar ≠ ζ := by
    exact (hSHCNonreal ζ hζ).symm
  have hτ₁InjOn :
      ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC →
        ∀ η : Section1.ClassFunction M, η ∈ SHC → τ₁ ξ = τ₁ η → ξ = η := by
    intro ξ hξ η hη hEq
    by_contra hne
    have hξIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ξ p q
      h11 hNotation hSHC hξ
    have hηIrr := theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ η p q
      h11 hNotation hSHC hη
    have hsourceZero : Section1.scalarProduct M ξ η = 0 :=
      Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hξIrr hηIrr hne
    have himage := hExt.1 ξ η (Section5.integerSpan_of_mem SHC hξ)
      (Section5.integerSpan_of_mem SHC hη)
    have hself := hExt.1 η η (Section5.integerSpan_of_mem SHC hη)
      (Section5.integerSpan_of_mem SHC hη)
    have hηself : Section1.scalarProduct M η η = 1 :=
      Section10.scalarProduct_irreducible_self hηIrr
    rw [hEq, hself, hηself, hsourceZero] at himage
    norm_num at himage
  have hDchi_zetaBar :
      χ ≠ τ₁ ζ → χ = -τ₁ ζbar := by
    intro hχζ
    exact hDchi hχζ ζbar hζbar hζbar_ne
  have hSHC_le_pair :
      χ ≠ τ₁ ζ →
        ∀ ξ : Section1.ClassFunction M, ξ ∈ SHC → ξ = ζ ∨ ξ = ζbar := by
    intro hχζ ξ hξ
    by_cases hξζ : ξ = ζ
    · exact Or.inl hξζ
    · right
      apply hτ₁InjOn ξ hξ ζbar hζbar
      have hξEq := hDchi hχζ ξ hξ hξζ
      have hbarEq := hDchi_zetaBar hχζ
      apply neg_injective
      rw [← hξEq, ← hbarEq]
  have hReplacement :
      theorem_11_8_4_replacementData SHC τ τ₁ ζ
        (Section10.muColumn μ j0) (fun i : I => σ (ω i j0)) := by
    refine ⟨χ, hχDecomposition.1, ?_⟩
    by_cases hχζ : χ = τ₁ ζ
    · exact Or.inl hχζ
    · right
      let τ₁' := theorem_11_8_dualCoherentMap τ₁ ζ ζbar
      have hζbarIrr : Section1.IsIrreducibleCharacterOnGroup ζbar :=
        theorem_11_9_SHC_irreducible_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ
          ζbar p q h11 hNotation hSHC hζbar
      have hζbarDegree : Section1.degree ζbar = Section1.degree ζ := by
        rw [theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
          M MF H U C H0 W1 W2 S SHC τ ζbar p q h11 hSHC hζbar,
          hζDegree]
      have hζDegreeNe : Section1.degree ζ ≠ 0 := by
        rw [hζDegree]
        exact_mod_cast (Nat.card_pos : 0 < Nat.card W1).ne'
      have hExt' : Section7.isCoherentExtension SHC τ τ₁' :=
        theorem_11_8_dualCoherentMap_isCoherentExtension SHC τ τ₁ ζ ζbar
          hζ hζbar (hSHC_le_pair hχζ) (hSHCNonreal ζ hζ) hζIrr hζbarIrr
          hζbarDegree hζDegreeNe hExt
      have hζζ : Section1.scalarProduct M ζ ζ = 1 :=
        Section10.scalarProduct_irreducible_self hζIrr
      have hbarbar : Section1.scalarProduct M ζbar ζbar = 1 :=
        Section10.scalarProduct_irreducible_self hζbarIrr
      have hζbarsp : Section1.scalarProduct M ζ ζbar = 0 :=
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr hζbarIrr
          (hSHCNonreal ζ hζ)
      have hbarζsp : Section1.scalarProduct M ζbar ζ = 0 :=
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζbarIrr hζIrr
          (hSHCNonreal ζ hζ).symm
      have hdualζ :=
        (theorem_11_8_dualCoherentMap_apply_pair τ₁ ζ ζbar
          hζζ hbarbar hζbarsp hbarζsp).1
      refine ⟨τ₁', hExt', ?_⟩
      exact (hDchi_zetaBar hχζ).trans hdualζ.symm
  rcases theorem_11_8_4_exists_replacement_extension
      M W SHC R σ τ τ₁ ζ (Section10.muColumn μ j0) (fun i : I => ω i j0)
      hR hζ hExt hOrth hReplacement with
    ⟨τ₁', hExt', hbase⟩
  have h11Full := h11
  rcases theorem_11_8_1_outputs_of_hypothesis M MF H U C H0 W1 W2 S SHC τ j0 μ δSign
      p q d u n δ h11Full hUniform hSHC hu hCount with
    ⟨hdu, hδ, hncard, _hnquot⟩
  have hTrans1' : transformedSubfamily SHC (SHC.image τ₁') τ₁' := by
    intro psi
    constructor
    · intro hpsi
      rcases Finset.mem_image.mp hpsi with ⟨xi, hxi, rfl⟩
      exact ⟨xi, hxi, rfl⟩
    · rintro ⟨xi, hxi, rfl⟩
      exact Finset.mem_image.mpr ⟨xi, hxi, rfl⟩
  have hReality : theorem_11_8_3_realityData τ τ₁' μ
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ n δ j0 :=
    theorem_11_8_3_realityData_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁' ζ
      p q d n δ h11Full hNotation hSHC hζ hUniform hExt' hδ
  have hProjection : ∀ i j, j ≠ j0 →
      ∃ X : Section1.ClassFunction G, ∃ a : ℕ,
        theorem_11_8_2_projectionData (SHC.image τ₁') τ τ₁'
          (Section10.alphaChar μ ζ n δ j0 i j) ζ X
          (σ (ω i j)) (σ (ω i j0)) a n :=
    theorem_11_8_2_projectionData_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁' ζ
      p q d n u δ h11Full hNotation hSHC hζ hUniform hCount hExt'
      hdu hδ hncard
  have hScalar : ∀ i j, i ≠ i0 → j ≠ j0 →
      ∀ X : Section1.ClassFunction G, ∀ a : ℕ,
        theorem_11_8_2_expansionData (SHC.image τ₁') τ τ₁'
          (Section10.alphaChar μ ζ n δ j0 i j) ζ X
          (σ (ω i j)) (σ (ω i j0)) a n →
          theorem_11_8_5_scalarData a := by
    intro i j hi hj X a hexp
    exact theorem_11_8_5_scalarData_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ τ₁' ζ
      p q d n δ h11Full hNotation hSHC hζ hUniform hExt' hδ hReality
      hbase hi hj hexp
  have h11Fields := h11Full
  rcases h11Fields with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOdd, _h92⟩
  have hUniformFields := hUniform
  rcases hUniformFields with
    ⟨hI, _hJ, _hPrime, _hdpos, _hδsign, _hnpos, _hdeg, _hsign, _hdn⟩
  have hIcard : Fintype.card I = q := by
    simpa [Nat.card_eq_fintype_card, hqW1] using hI
  have hCountFields := hCount
  rcases hCountFields with ⟨_hcol, hcount, _hcardquot⟩
  have hd_sum : d = n * Fintype.card I + 1 := by
    rw [hdu, hIcard, hncard, hcount]
  rcases theorem_11_8_3 M W1 W2 W A A0 SHC i0 j0 μ δSign ω σ τ τ₁' ζ
      d n δ hNotation hUniform hζ hExt' hδ hReality with
    ⟨beta, hBeta⟩
  have hrow : ∃ i : I, i ≠ i0 :=
    theorem_11_8_exists_ne_base_row_of_hypothesis (M := M) (MF := MF) (H := H)
      (U := U) (C := C) (H0 := H0) (W1 := W1) (W2 := W2) (S := S)
      (τ := τ) (j0 := j0) (μ := μ) (δSign := δSign) (p := p) (q := q)
      (d := d) (n := n) (δ := δ) i0 h11Full hUniform
  have hnonbase :
      ∀ i : I, i ≠ i0 → ∀ j : J, j ≠ j0 →
        τ (Section10.alphaChar μ ζ n δ j0 i j) =
          σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁' ζ := by
    intro i hi j hj
    rcases hProjection i j hj with ⟨X, a, hproj⟩
    rcases theorem_11_8_2 M W1 W2 W A A0 SHC (SHC.image τ₁') i0 j0
        μ δSign ω σ τ τ₁' ζ i j d n δ hNotation hUniform hj hζ hTrans1'
        hExt' hδ hncard ⟨X, a, hproj⟩ with
      ⟨X', a', hexp⟩
    exact theorem_11_8_5_alpha_tau_eq_of_scalarData (SHC.image τ₁') i0 j0
      τ τ₁' μ ω σ i j ζ (Section10.muColumn μ j0) X' beta a' n δ hi hj
      hexp hBeta hbase (hScalar i j hi hj X' a' hexp)
  have halpha :
      ∀ i j, j ≠ j0 →
        τ (Section10.alphaChar μ ζ n δ j0 i j) =
          σ (ω i j) - σ (ω i j0) - (n : ℂ) • τ₁' ζ := by
    intro i j hj
    exact theorem_11_8_alpha_tau_eq_all_rows_of_nonbase τ τ₁'
      (fun i j => Section10.alphaChar μ ζ n δ j0 i j)
      (fun i j => σ (ω i j)) (fun i => σ (ω i j0)) ζ i0 j0 beta n
      (j := j) hj hrow hBeta (fun i hi => hnonbase i hi j hj) i
  have hTheta : ∀ j, j ≠ j0 →
      τ (Section10.muColumn μ j - (d : ℂ) • ζ) =
        Section4Scratch.omegaColumnSigma σ ω j - (d : ℂ) • τ₁' ζ := by
    intro j hj
    simpa [Section4Scratch.omegaColumnSigma] using
      (theorem_11_8_tau_muColumn_sub_smul_eq_sum_omega
        μ ω σ τ τ₁' ζ j0 j n d δ hδ hd_sum hbase
          (fun i => halpha i j hj))
  have hmem : ∀ j, j ≠ j0 → Section10.muColumn μ j ∈ S2 :=
    theorem_11_8_6_all_nonbase_muColumn_mem_S2_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 μ δSign ω σ τ
      p q u h11Full hNotation hSHC hSCsub hS2 hu
  have hCohS2 : Section6.coherentFamily S2 τ :=
    theorem_11_8_6_coherentFamily_S2_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 μ δSign ω σ τ
      p q u h11Full hNotation hSHC hSCsub hS2 hu
  rcases theorem_11_8_6_exists_extension_with_columns_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC SC S2 i0 j0 μ δSign ω σ τ
      τ₁' ζ p q u d n δ h11Full hNotation hSHC hSCsub hS2 hu hUniform hδ
      hζ hExt' hTheta with
    ⟨τ₂, hExt2, hτ₂⟩
  have hSHCsub : SHC ⊆ S := theorem_11_8_SHC_subset_S hSHC
  have hS2sub : S2 ⊆ S := by
    intro xi hxi
    exact (hSCsub.2 xi).mp ((hS2 xi).mp hxi).1 |>.1
  have hSHCclosed : ∀ xi : Section1.ClassFunction M, xi ∈ SHC →
      Section1.conjugateCharacter xi ∈ SHC := hSHCConjugateClosed
  have hSCclosed : ∀ xi : Section1.ClassFunction M, xi ∈ SC →
      Section1.conjugateCharacter xi ∈ SC := by
    intro xi hxi
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 C S SC τ p q h11Full hSCsub xi hxi
  have hS2closed : ∀ xi : Section1.ClassFunction M, xi ∈ S2 →
      Section1.conjugateCharacter xi ∈ S2 := by
    intro xi hxi
    rcases (hS2 xi).mp hxi with ⟨hxiSC, hxiNotSHC⟩
    apply (hS2 (Section1.conjugateCharacter xi)).mpr
    refine ⟨hSCclosed xi hxiSC, ?_⟩
    intro hbarSHC
    apply hxiNotSHC
    have hback := hSHCclosed (Section1.conjugateCharacter xi) hbarSHC
    simpa [Section6.theorem_6_6_conjugateCharacter_involutive] using hback
  have hDisjoint : Disjoint SHC S2 := by
    rw [Finset.disjoint_left]
    intro xi hxiSHC hxiS2
    exact ((hS2 xi).mp hxiS2).2 hxiSHC
  have h52 : Section5.hypothesis_5_2_statement S τ :=
    Section10.hypothesis_5_2_of_hypothesis_10_1_supported_data h11Full.1
  have hOrthImages :
      Section5.orthogonalFinsets (SHC.image τ₁') (S2.image τ₂) :=
    theorem_11_8_6_orthogonal_images_of_disjoint_subfamilies
      S SHC S2 τ τ₁' τ₂ h52 hSHCsub hS2sub hSHCclosed hS2closed
      hDisjoint hExt' hExt2
  have hCross :
      Section5.orthogonalFinsets (S2.image τ₂) (SHC.image τ₁') :=
    theorem_11_8_6_orthogonal_images_of_disjoint_subfamilies
      S S2 SHC τ τ₂ τ₁' h52 hS2sub hSHCsub hS2closed hSHCclosed
      hDisjoint.symm hExt2 hExt'
  have hTrans2 : transformedSubfamily S2 (S2.image τ₂) τ₂ := by
    intro psi
    constructor
    · intro hpsi
      rcases Finset.mem_image.mp hpsi with ⟨xi, hxi, rfl⟩
      exact ⟨xi, hxi, rfl⟩
    · rintro ⟨xi, hxi, rfl⟩
      exact Finset.mem_image.mpr ⟨xi, hxi, rfl⟩
  rcases theorem_11_8_exists_ne_base_of_uniform hUniform with ⟨j, hj⟩
  have hColumnData := theorem_11_8_6_columnData_of_alpha_formula
    S2 μ ω σ τ τ₁' τ₂ ζ j0 n d δ hδ hd_sum hbase halpha hmem hτ₂ j hj
  have hPhiSpan : Section5.integerSpan SHC ((d : ℂ) • ζ) := by
    simpa using Section5.integerSpan_zsmul (S := SHC) (d : ℤ)
      (Section5.integerSpan_of_mem SHC hζ)
  have hThetaOn : Section1.supportedOn
      (Section10.muColumn μ j - (d : ℂ) • ζ) Section5.puncturedSet := by
    apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
    change Section1.degree (Section10.muColumn μ j) -
      (d : ℂ) * Section1.degree ζ = 0
    rw [theorem_11_8_1_degree_muColumn_of_uniform hUniform hj, hζDegree]
    ring
  have hAnchor :
      τ (Section10.muColumn μ j - (d : ℂ) • ζ) =
        τ₂ (Section10.muColumn μ j) - τ₁' ((d : ℂ) • ζ) := by
    simpa only [map_smul] using hColumnData.2.1
  have hCohSC : Section6.coherentFamily SC τ :=
    theorem_11_8_6_coherent_union_of_anchor
      M S SHC SC S2 μ τ τ₁' τ₂ ζ j d h52 hS2sub hSHCsub hS2closed
      hSHCclosed hDisjoint.symm hExt2 hExt' hCross hColumnData.1 hPhiSpan
      hThetaOn hAnchor hSCeq
  refine ⟨τ₁', hExt', hReality, hbase, hProjection, hScalar, ?_⟩
  exact ⟨S2.image τ₂, τ₂, hTrans2, hOrthImages, hCohS2, hmem, hτ₂, hCohSC⟩

/-- Proof of `theorem_11_8_statement` reduced to the named source payload. -/
public theorem theorem_11_8
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              theorem_11_8_nonorthogonality R τ ζ (Section10.muColumn μ j0)
                (fun i : I => σ (ω i j0)) := by
  intro h11 hNotation hSHC hζ hR
  exact theorem_11_8_of_source_data_after_initial_bridge
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    (theorem_11_8_source_payload_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR)
    h11 hNotation hSHC hζ hR


private theorem theorem_11_9_not_card_W1_lt_W2_of_theorem_11_8
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section1.IsIrreducibleCharacterOnGroup ζ →
                Section1.degree ζ = (Nat.card W1 : ℂ) →
                  ¬ Nat.card W1 < Nat.card W2 := by
  intro h11 hNotation hSHC hζ hR hζIrr hζDegree hlt
  have hnonorth :
      theorem_11_8_nonorthogonality R τ ζ (Section10.muColumn μ j0)
        (fun i : I => σ (ω i j0)) :=
    theorem_11_8 M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  have hζS : ζ ∈ S := by
    exact ((hSHC.2 ζ).mp hζ).1
  rcases Section10.theorem_10_9_supported_decomposition_source
      h10 hNotation rfl hζS hζIrr hζDegree hlt with
    ⟨χ, hχ⟩
  rcases hχ with ⟨hdecomp, _hvirt, horthSigma, _hnorm⟩
  have horthχ : Section5.orthogonalToFinset R χ :=
    orthogonalToFinset_of_transformedIrreducibleFamily hR horthSigma
  have horthNegχ : Section5.orthogonalToFinset R (-χ) := by
    intro ψ hψ
    have hzero : Section1.scalarProduct G χ ψ = 0 := horthχ hψ
    have hneg :
        Section1.scalarProduct G (-χ) ψ = -Section1.scalarProduct G χ ψ := by
      simp [Section1.scalarProduct, Finset.sum_neg_distrib]
    rw [hneg, hzero]
    norm_num
  have hdiff :
      τ (Section10.muColumn μ j0) - τ ζ -
          Finset.sum Finset.univ (fun i : I => σ (ω i j0)) = -χ := by
    rw [← map_sub, hdecomp]
    abel
  have horthTarget :
      Section5.orthogonalToFinset R
        (τ (Section10.muColumn μ j0 - ζ) -
          Finset.sum Finset.univ (fun i : I => σ (ω i j0))) := by
    simpa [hdiff] using horthNegχ
  exact hnonorth horthTarget

private theorem theorem_11_9_q_gt_p_of_theorem_11_8
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section1.IsIrreducibleCharacterOnGroup ζ →
                Section1.degree ζ = (Nat.card W1 : ℂ) →
                  q > p := by
  intro h11 hNotation hSHC hζ hR hζIrr hζDegree
  have hnotCard :
      ¬ Nat.card W1 < Nat.card W2 :=
    theorem_11_9_not_card_W1_lt_W2_of_theorem_11_8
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR hζIrr hζDegree
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨_hp, _hq, _hpodd, _hqodd, hpq⟩
  rcases h11 with
    ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, hpW2, hqW1, _hPDef, _hOddAnd92⟩
  have hnot_q_lt_p : ¬ q < p := by
    intro hqp
    exact hnotCard (by simpa [hqW1, hpW2] using hqp)
  omega

private theorem theorem_11_9_q_gt_p_after_character_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              q > p := by
  intro h11 hNotation hSHC hζ hR
  exact theorem_11_9_q_gt_p_of_theorem_11_8
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    h11 hNotation hSHC hζ hR
    (theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ)
    (theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ)

private theorem theorem_11_9_case_a_parameter_lt_p
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U C H0 W1 W2 : Subgroup G)
    (p q a : ℕ) :
    Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
      a < p := by
  intro hcaseA
  rcases hcaseA with
    ⟨_h92, _hH0MF, _hCentIn, hp, _hq, _hpdata, _hdecomp, _hcard,
      hadiv, _hembed⟩
  have hp_pred_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hale : a ≤ p - 1 := Nat.le_of_dvd hp_pred_pos hadiv
  exact lt_of_le_of_lt hale (Nat.sub_one_lt (Nat.ne_of_gt hp.pos))

private theorem theorem_11_9_case_a_false_of_q_le_parameter
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U C H0 W1 W2 : Subgroup G)
    (p q a : ℕ) :
    Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
      q ≤ a →
        q > p →
          False := by
  intro hcaseA hqle hqgt
  have halt : a < p :=
    theorem_11_9_case_a_parameter_lt_p M MF U C H0 W1 W2 p q a hcaseA
  omega

/-- The fixed-point-free quotient action step in PF `(11.9)(c)` is used only
arithmetically here: once it gives `q ∣ u - 1` with `u > 1`, it gives
`q < u`. -/
private theorem theorem_11_9_q_lt_quotient_of_dvd_sub_one
    (q u : ℕ) :
    1 < u →
      q ∣ u - 1 →
        q < u := by
  intro hu hq_dvd
  have hpred_pos : 0 < u - 1 := Nat.sub_pos_of_lt hu
  have hq_le_pred : q ≤ u - 1 := Nat.le_of_dvd hpred_pos hq_dvd
  exact lt_of_le_of_lt hq_le_pred
    (Nat.sub_one_lt (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hu)))

/-- Source-shaped numeric bridge for the case `(9.7.a)` contradiction in
PF `(11.9)(c)`: the textbook proves `q < u = a`, and the downstream assembly
only needs the weaker `q ≤ a`. -/
private theorem theorem_11_9_q_le_parameter_of_quotient_equality
    (q a u : ℕ) :
    1 < u →
      q ∣ u - 1 →
        a = u →
          q ≤ a := by
  intro hu hq_dvd hau
  have hqu : q < u := theorem_11_9_q_lt_quotient_of_dvd_sub_one q u hu hq_dvd
  simpa [hau] using hqu.le

private theorem theorem_11_9_q_le_parameter_of_quotient_source
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U C H0 W1 W2 : Subgroup G)
    (p q : ℕ) :
    (∀ a : ℕ,
      Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
        Section9.case_9_7_a_pairingVanishingData MF U H0 q →
          ∃ u : ℕ, 1 < u ∧ q ∣ u - 1 ∧ a = u) →
      ∀ a : ℕ,
        Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
          Section9.case_9_7_a_pairingVanishingData MF U H0 q →
            q ≤ a := by
  intro hsource a hcaseA hpairing
  rcases hsource a hcaseA hpairing with ⟨u, hu, hq_dvd, hau⟩
  exact theorem_11_9_q_le_parameter_of_quotient_equality q a u hu hq_dvd hau

private theorem theorem_11_9_W1_le_normalizer_U_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      W1 ≤ Subgroup.normalizer (U : Set G) := by
  intro h11
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, _hUnil,
      hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
      _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
  intro w hw
  exact (mem_subgroupNormalizerIn.mp (hW1normU hw)).1

private theorem theorem_11_9_W1_card_coprime_U_card_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Nat.Coprime (Nat.card W1) (Nat.card U) := by
  intro h11
  let D : Subgroup G := ambientDerivedSubgroup M
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, hW1hall, hcompMW1, hUleD, _hUnil,
      _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
      _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
  rcases hW1hall with ⟨hW1M_hall, hHallW1M⟩
  have hDleM : D ≤ M := by
    dsimp [D]
    exact section15_ambientDerived_le
  have hDnormalM : (D.subgroupOf M).Normal := by
    dsimp [D]
    exact (section12_normalIn_ambientDerivedSubgroup (E := M)).2
  have hDnormalInM : section10NormalIn D M := ⟨hDleM, hDnormalM⟩
  have hDcompW1 : (D.subgroupOf M).IsComplement' (W1.subgroupOf M) :=
    theorem_11_3_complementIn_left_normal_isComplement'
      (D := M) (K := D) (L := W1)
      (by simpa [D] using hcompMW1) hDnormalInM
  have hW1index : (W1.subgroupOf M).index = Nat.card D := by
    have hidx := hDcompW1.index_eq_card
    rw [rankThree_card_subgroupOf_eq D M hDleM] at hidx
    exact hidx
  have hW1cardSub : Nat.card (W1.subgroupOf M) = Nat.card W1 :=
    rankThree_card_subgroupOf_eq W1 M hW1M_hall
  have hcopD : Nat.Coprime (Nat.card W1) (Nat.card D) := by
    have hcopSub : Nat.Coprime (Nat.card (W1.subgroupOf M)) (Nat.card D) := by
      simpa [Nat.card_eq_fintype_card, hW1index] using hHallW1M.card_coprime_index
    rw [hW1cardSub] at hcopSub
    exact hcopSub
  have hUcardDvdD : Nat.card U ∣ Nat.card D :=
    Subgroup.card_dvd_of_le (by simpa [D] using hUleD)
  exact Nat.Coprime.of_dvd_right hUcardDvdD hcopD

private theorem theorem_11_9_fixedPointSubgroup_U_le_C_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q) →
      letI : Subgroup.Normalizes W1 U :=
        ⟨theorem_11_9_W1_le_normalizer_U_of_hypothesis
          M MF H U C H0 W1 W2 S τ p q h11⟩
      fixedPointSubgroup W1 U ≤ C.subgroupOf U := by
  intro h11
  have hW1normU : W1 ≤ Subgroup.normalizer (U : Set G) :=
    theorem_11_9_W1_le_normalizer_U_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  let : Subgroup.Normalizes W1 U := ⟨hW1normU⟩
  intro x hxfix
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  rcases hPDef with
    ⟨_hMF, _hW1cyc, hW1ne, _hW1hall, _hcompMW1, hUleD, _hUnil,
      _hW1normU, hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
      hW2le, _hW2cyc, _hW2ne, hcentW1, _hW0norm⟩
  rcases Subgroup.ne_bot_iff_exists_ne_one.mp hW1ne with ⟨w, hw_ne⟩
  let wG : G := (w : G)
  have hwW1 : wG ∈ W1 := w.property
  have hwG_ne : wG ≠ 1 := by
    intro hw
    apply hw_ne
    exact Subtype.ext hw
  have hxD : (x : G) ∈ ambientDerivedSubgroup M := hUleD x.property
  have hxfix_w : w • x = x := by
    simpa using hxfix w
  have hxconj : wG * (x : G) * wG⁻¹ = (x : G) := by
    simpa [wG, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe] using
      congrArg Subtype.val hxfix_w
  have hxcomm : (x : G) * wG = wG * (x : G) := by
    have hmul := congrArg (fun t : G => t * wG) hxconj
    simpa [wG, mul_assoc] using hmul.symm
  have hxcent : (x : G) ∈ elementCentralizerIn (ambientDerivedSubgroup M) wG := by
    refine ⟨hxD, ?_⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr hxcomm
  have hxW2 : (x : G) ∈ W2 := by
    simpa [hcentW1 wG hwW1 hwG_ne] using hxcent
  have hxMF : (x : G) ∈ MF := (le_inf_iff.mp hW2le).1 hxW2
  have hxBot : (x : G) ∈ (⊥ : Subgroup G) := by
    have hdisj : Disjoint MF U := hcompDU.2.2.2
    have hbot : MF ⊓ U = (⊥ : Subgroup G) := by
      simpa [disjoint_iff] using hdisj
    have hxInf : (x : G) ∈ MF ⊓ U := ⟨hxMF, x.property⟩
    simpa [hbot] using hxInf
  have hxone : (x : G) = 1 := by
    simpa using hxBot
  simp [Subgroup.mem_subgroupOf, hxone]

private theorem theorem_11_9_quotient_card_gt_one_and_dvd_sub_one_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.quotientBarUCardinality U C u →
        1 < u ∧ q ∣ u - 1 := by
  intro h11 hBarU
  constructor
  · have hgt : 1 < Nat.card U / Nat.card C :=
      theorem_11_5_card_U_div_card_C_gt_one M MF H U C H0 W1 W2 S τ p q h11
    have hu_eq : u = Nat.card U / Nat.card C :=
      theorem_11_quotientBarUCardinality_eq_card_div U C u hBarU
    simpa [hu_eq] using hgt
  · classical
    rcases hBarU with ⟨_hCU, hnormal, hcardUquot⟩
    have hW1normU : W1 ≤ Subgroup.normalizer (U : Set G) :=
      theorem_11_9_W1_le_normalizer_U_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11
    let : Subgroup.Normalizes W1 U := ⟨hW1normU⟩
    let : (C.subgroupOf U).Normal := hnormal
    have hCeqDer : C = ambientDerivedSubgroup U :=
      (theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11).2.2.2
    have hCsub_eq : C.subgroupOf U = commutator U := by
      rw [hCeqDer]
      exact (section15_ambientDerived_subgroupOf_eq (G := G) (M := U)).trans
        (Subgroup.derivedSeries_one U)
    have hInv : IsInvariant W1 U (C.subgroupOf U) := by
      rw [hCsub_eq]
      exact isInvariant_of_characteristic (A := W1) (G := U) (commutator U)
    let : MulDistribMulAction W1 (U ⧸ C.subgroupOf U) :=
      quotientMulDistribMulAction (A := W1) (G := U) (C.subgroupOf U) hInv
    let : MulAction.QuotientAction W1 (C.subgroupOf U) :=
      quotientAction_of_isInvariant (A := W1) (C.subgroupOf U) hInv
    have hUsolv : Group.IsSolvable U := by
      have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
        theorem_11_typePDefinitionData_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
      rcases hPDef with
        ⟨_hMF, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD, hUnil,
          _hW1normU, _hcompDU, _hMFnotCyc, _hSecond, _hfitMF, _hfitD,
          _hW2le, _hW2cyc, _hW2ne, _hcentW1, _hW0norm⟩
      have : Group.IsNilpotent U := hUnil
      infer_instance
    have hcop : Nat.Coprime (Nat.card W1) (Nat.card U) :=
      theorem_11_9_W1_card_coprime_U_card_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11
    have hfix_le : fixedPointSubgroup W1 U ≤ C.subgroupOf U := by
      exact theorem_11_9_fixedPointSubgroup_U_le_C_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11
    have hfix_map_bot :
        (fixedPointSubgroup W1 U).map (QuotientGroup.mk' (C.subgroupOf U)) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact hfix_le
    have hfix_quot_eq :
        fixedPointSubgroup W1 (U ⧸ C.subgroupOf U) =
          (fixedPointSubgroup W1 U).map (QuotientGroup.mk' (C.subgroupOf U)) :=
      fixedPointSubgroup_quotient_eq_map_of_solvable_coprime_action
        (G := U) (A := W1) hUsolv hcop (π := (∅ : Set Nat.Primes))
        (C.subgroupOf U) hInv
    have hfix_quot_bot : fixedPointSubgroup W1 (U ⧸ C.subgroupOf U) = ⊥ := by
      rw [hfix_quot_eq, hfix_map_bot]
    have hqprime : Nat.Prime q :=
      (theorem_11_3_arithmetic_data_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11).2.1
    have : Fact (Nat.Prime q) := ⟨hqprime⟩
    have hqW1 : q = Nat.card W1 := by
      rcases h11 with
        ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
          _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef⟩
      exact hqW1
    have hW1card : Nat.card W1 = q := hqW1.symm
    have hfree :
        ∀ a : W1, a ≠ 1 → ∀ x : U ⧸ C.subgroupOf U, a • x = x → x = 1 := by
      intro a ha x hax
      have hxfix : x ∈ fixedPointSubgroup W1 (U ⧸ C.subgroupOf U) := by
        change ∀ b : W1, b • x = x
        intro b
        have hbz : b ∈ Subgroup.zpowers a :=
          mem_zpowers_of_prime_card (G := W1) (p := q) hW1card
            (g := a) (g' := b) ha
        rcases (Subgroup.mem_zpowers_iff.mp hbz) with ⟨k, hk⟩
        have hxfixa : x ∈ MulAction.fixedBy (U ⧸ C.subgroupOf U) a := by
          rw [MulAction.mem_fixedBy]
          exact hax
        have hxpow := MulAction.mem_fixedBy_zpow hxfixa k
        rw [MulAction.mem_fixedBy] at hxpow
        simpa [hk] using hxpow
      have hxbot : x ∈ (⊥ : Subgroup (U ⧸ C.subgroupOf U)) := by
        simpa [hfix_quot_bot] using hxfix
      simpa using hxbot
    have hdvd :
        Nat.card W1 ∣ Nat.card (U ⧸ C.subgroupOf U) - 1 :=
      Glauberman.Dickson.h826_card_actor_dvd_group_card_sub_one
        (A := W1) (E := U ⧸ C.subgroupOf U) hfree
    have hW1cardFintype : Fintype.card W1 = q := by
      simpa [Nat.card_eq_fintype_card] using hW1card
    have hcardUquotFintype :
        Fintype.card (U ⧸ C.subgroupOf U) = u := by
      simpa [Nat.card_eq_fintype_card] using hcardUquot
    simpa [Nat.card_eq_fintype_card, hW1cardFintype, hcardUquotFintype] using hdvd

private theorem theorem_11_9_case_a_quotient_source_of_parameter_eq_card
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (∀ a : ℕ,
        Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
          Section9.case_9_7_a_pairingVanishingData MF U H0 q →
            a = Nat.card U / Nat.card C) →
        ∀ a : ℕ,
          Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
            Section9.case_9_7_a_pairingVanishingData MF U H0 q →
              ∃ u : ℕ, 1 < u ∧ q ∣ u - 1 ∧ a = u := by
  intro h11 hparameter_eq a hcaseA hpairing
  rcases theorem_11_quotientBarUCardinality_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u, hBarU⟩
  rcases theorem_11_9_quotient_card_gt_one_and_dvd_sub_one_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q u h11 hBarU with
    ⟨hu_gt, hq_dvd⟩
  have hu_eq : u = Nat.card U / Nat.card C :=
    theorem_11_quotientBarUCardinality_eq_card_div U C u hBarU
  exact ⟨u, hu_gt, hq_dvd, (hparameter_eq a hcaseA hpairing).trans hu_eq.symm⟩

private theorem theorem_11_9_no_case_a_of_q_le_parameter_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              (∀ a : ℕ,
                Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                    q ≤ a) →
              ∀ a : ℕ,
                Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                    False := by
  intro h11 hNotation hSHC hζ hR hqle a hcaseA hpairing
  exact theorem_11_9_case_a_false_of_q_le_parameter M MF U C H0 W1 W2 p q a
    hcaseA (hqle a hcaseA hpairing)
    (theorem_11_9_q_gt_p_after_character_bridge
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR)

/-- Any two source Type-P complements for the same maximal subgroup are
conjugate inside its derived subgroup. -/
public theorem theorem_11_exists_conj_eq_of_typeP_complements
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {M MF U W1 W2 V W1' W2' : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hU : Section8.typePDefinitionData M MF U W1 W2)
    (hV : Section8.typePDefinitionData M MF V W1' W2') :
    ∃ d : ambientDerivedSubgroup M, U = V.conjBy (d : G) := by
  classical
  let D : Subgroup G := ambientDerivedSubgroup M
  have hall_complement :
      ∀ {X X1 X2 : Subgroup G},
        Section8.typePDefinitionData M MF X X1 X2 →
          IsHallSubgroup (subgroupPrimeSet MF)ᶜ (X.subgroupOf D) := by
    intro X X1 X2 hX
    rcases hX with
      ⟨hMF, _hX1cyc, _hX1ne, _hX1Hall, _hMcomp, _hXleD, _hXnil,
        _hX1norm, hCompX, _hMFnoncyc, _hSecond, _hFit, _hFitLe,
        _hX2le, _hX2cyc, _hX2ne, _hCent, _hNorm⟩
    have hDleM : D ≤ M := by
      simpa [D] using
        (section15_ambientDerived_le (G := G) (M := M))
    have hMFHallD :
        IsHallSubgroup (subgroupPrimeSet MF) (MF.subgroupOf D) :=
      Section8.typeP_mf_hallSubgroup_in_intermediate hMF
        (by simpa [D] using hCompX.1) hDleM
    have hMFnormD : section10NormalIn MF D := by
      rcases hMF with
        ⟨⟨hMFM, hMFnormM, _hMFnil, _hMFHallM⟩, _hMFmax⟩
      have hMFleD : MF ≤ D := by simpa [D] using hCompX.1
      refine ⟨hMFleD, ?_⟩
      have hMleNorm : M ≤ Subgroup.normalizer (MF : Set G) :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer hMFM).1 hMFnormM
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer hMFleD).2
        (hDleM.trans hMleNorm)
    have hCompLocal :
        (MF.subgroupOf D).IsComplement' (X.subgroupOf D) :=
      theorem_11_3_complementIn_left_normal_isComplement'
        (by simpa [D] using hCompX) hMFnormD
    exact section15_isHall_compl_of_isHall_complement hMFHallD hCompLocal
  have hUHallD :
      IsHallSubgroup (subgroupPrimeSet MF)ᶜ (U.subgroupOf D) :=
    hall_complement hU
  have hVHallD :
      IsHallSubgroup (subgroupPrimeSet MF)ᶜ (V.subgroupOf D) :=
    hall_complement hV
  have hDleM : D ≤ M := by
    simpa [D] using
      (section15_ambientDerived_le (G := G) (M := M))
  have hDneTop : D ≠ ⊤ := by
    intro hDtop
    apply hM.1
    apply top_unique
    intro x _hx
    exact hDleM (by simp [hDtop])
  have hDsolv : Group.IsSolvable D :=
    IsMinCE.proper_subgroups_solvable D (lt_top_iff_ne_top.2 hDneTop)
  rcases exists_conj_eq_of_isHallSubgroup_of_solvable
      (G := D) hDsolv
      (π := (subgroupPrimeSet MF)ᶜ)
      (H₁ := V.subgroupOf D) (H₂ := U.subgroupOf D)
      hVHallD hUHallD with
    ⟨d, hd⟩
  have hUD : U ≤ D := by
    rcases hU with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1Hall, _hMcomp, _hUleD, _hUnil,
        _hW1norm, hCompU, _hMFnoncyc, _hSecond, _hFit, _hFitLe,
        _hW2le, _hW2cyc, _hW2ne, _hCent, _hNorm⟩
    simpa [D] using hCompU.2.1
  have hVD : V ≤ D := by
    rcases hV with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1Hall, _hMcomp, _hVleD, _hVnil,
        _hW1norm, hCompV, _hMFnoncyc, _hSecond, _hFit, _hFitLe,
        _hW2le, _hW2cyc, _hW2ne, _hCent, _hNorm⟩
    simpa [D] using hCompV.2.1
  refine ⟨d, ?_⟩
  ext x
  constructor
  · intro hxU
    have hxloc : (⟨x, hUD hxU⟩ : D) ∈ U.subgroupOf D := by
      simpa [Subgroup.mem_subgroupOf] using hxU
    rw [hd] at hxloc
    rcases Subgroup.mem_map.mp hxloc with ⟨y, hyVloc, hyx⟩
    have hyV : (y : G) ∈ V := by
      simpa [Subgroup.mem_subgroupOf] using hyVloc
    exact Subgroup.mem_map.mpr ⟨(y : G), hyV, by
      have hyxG := congrArg Subtype.val hyx
      simpa [MulAut.conj_apply] using hyxG⟩
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hyV, hyx⟩
    have hyD : y ∈ D := hVD hyV
    have hxD : x ∈ D := by
      rw [← hyx]
      exact D.mul_mem (D.mul_mem d.property hyD) (D.inv_mem d.property)
    have hxloc : (⟨x, hxD⟩ : D) ∈ U.subgroupOf D := by
      rw [hd]
      refine Subgroup.mem_map.mpr ⟨(⟨y, hyD⟩ : D), ?_, ?_⟩
      · simpa [Subgroup.mem_subgroupOf] using hyV
      · apply Subtype.ext
        simpa [MulAut.conj_apply] using hyx
    simpa [Subgroup.mem_subgroupOf] using hxloc

/-- The source Type-P data selected in Types III and IV satisfies PF
Hypothesis `(9.2)`. The branch conclusions are transported from the canonical
PF `(8.8)` complements by Hall conjugacy inside `M'`. -/
public theorem theorem_11_hypothesis_9_2_of_typeP_typeIIIIV
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {M MF U W1 W2 : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hMF : section16MFSubgroup M MF)
    (hP : Section8.typePDefinitionData M MF U W1 W2)
    (hCond : Section8.typeIIToIVSourceCondition M U W1)
    (hLate : section16TypeIII M MF ∨ section16TypeIV M MF) :
    Section9.hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := by
  classical
  have hTypeP : Section8.typePData M MF U W1 W2 :=
    ⟨hMF, Section8.section16TypeCommon_of_source_typeP_with_T6 hP
      (Section8.sourceTypeP_T6_of_source_typeP hM hMF hP)⟩
  have comm_of_eq_conjBy :
      ∀ {A B : Subgroup G} {d : G},
        A = B.conjBy d → IsMulCommutative B → IsMulCommutative A := by
    intro A B d hEq hcomm
    subst A
    apply Subgroup.map_isMulCommutative
  have not_comm_of_eq_conjBy :
      ∀ {A B : Subgroup G} {d : G},
        A = B.conjBy d → ¬ IsMulCommutative B → ¬ IsMulCommutative A := by
    intro A B d hEq hncomm hcommA
    have hBeq : B = A.conjBy d⁻¹ := by
      rw [hEq]
      exact (Subgroup.conjBy_inv B d).symm
    exact hncomm (comm_of_eq_conjBy hBeq hcommA)
  have normalizer_le_of_conjBy_eq :
      ∀ {A B : Subgroup G} {d : G},
        d ∈ M → B = A.conjBy d →
          Subgroup.normalizer (B : Set G) ≤ M →
            Subgroup.normalizer (A : Set G) ≤ M := by
    intro A B d hdM hEq hNormB n hn
    let a : G := d * n * d⁻¹
    have hAn : A.conjBy n = A :=
      conjBy_eq_of_mem_normalizer_local (G := G) hn
    have haNormB : a ∈ Subgroup.normalizer (B : Set G) := by
      apply mem_normalizer_of_conjBy_eq_local (G := G)
      calc
        B.conjBy a = (A.conjBy d).conjBy a := by rw [hEq]
        _ = A.conjBy (a * d) := Subgroup.conjBy_conjBy A d a
        _ = A.conjBy (d * n) := by
          congr 1
          simp [a, mul_assoc]
        _ = (A.conjBy n).conjBy d :=
          (Subgroup.conjBy_conjBy A n d).symm
        _ = A.conjBy d := by rw [hAn]
        _ = B := hEq.symm
    have haM : a ∈ M := hNormB haNormB
    have hn_eq : n = d⁻¹ * a * d := by simp [a, mul_assoc]
    rw [hn_eq]
    exact M.mul_mem (M.mul_mem (M.inv_mem hdM) haM) hdM
  refine
    { maximal := hM
      mf := hMF
      typeP := hTypeP
      typePDefinitionData := hP
      typeIIToIVSourceCondition := hCond
      typeIISource := ?_
      typeIIISource := ?_
      typeIVSource := ?_
      typeCases := Or.inr hLate
      q_eq := rfl }
  · intro hII
    exact False.elim
      (Section8.section16_not_typeIII_or_typeIV_of_typeII hM hMF hII hLate)
  · intro hIII
    rcases Section8.theorem_8_8_typeIII_to_source_public
        (G := G) (M := M) (MF := MF) hM hMF hIII with
      ⟨U', W1', W2', hP', _hCond', hcomm', hnorm'⟩
    rcases theorem_11_exists_conj_eq_of_typeP_complements
        (G := G) (M := M) (MF := MF)
        (U := U) (W1 := W1) (W2 := W2)
        (V := U') (W1' := W1') (W2' := W2') hM hP hP' with
      ⟨d, hUconj⟩
    have hdM : (d : G) ∈ M :=
      (section15_ambientDerived_le (G := G) (M := M)) d.property
    have hU'conj : U' = U.conjBy (d : G)⁻¹ := by
      rw [hUconj]
      exact (Subgroup.conjBy_inv U' (d : G)).symm
    exact ⟨comm_of_eq_conjBy hUconj hcomm',
      normalizer_le_of_conjBy_eq (M.inv_mem hdM) hU'conj hnorm'⟩
  · intro hIV
    rcases Section8.theorem_8_8_typeIV_to_source_public
        (G := G) (M := M) (MF := MF) hM hMF hIV with
      ⟨U', W1', W2', hP', _hCond', hncomm', hnorm'⟩
    rcases theorem_11_exists_conj_eq_of_typeP_complements
        (G := G) (M := M) (MF := MF)
        (U := U) (W1 := W1) (W2 := W2)
        (V := U') (W1' := W1') (W2' := W2') hM hP hP' with
      ⟨d, hUconj⟩
    have hdM : (d : G) ∈ M :=
      (section15_ambientDerived_le (G := G) (M := M)) d.property
    have hU'conj : U' = U.conjBy (d : G)⁻¹ := by
      rw [hUconj]
      exact (Subgroup.conjBy_inv U' (d : G)).symm
    exact ⟨not_comm_of_eq_conjBy hUconj hncomm',
      normalizer_le_of_conjBy_eq (M.inv_mem hdM) hU'conj hnorm'⟩

/-- In the Type-III/IV branch, the selected source Type-P witness determines
the late-case PF `(8.10)` notation with `M_s = M'`. -/
public theorem theorem_11_exists_notation_8_10_source_data_of_typeP_typeIIIIV
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {M MF U W1 W2 : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hMF : section16MFSubgroup M MF)
    (hP : Section8.typePDefinitionData M MF U W1 W2)
    (hCond : Section8.typeIIToIVSourceCondition M U W1)
    (hLate : section16TypeIII M MF ∨ section16TypeIV M MF) :
    ∃ A A0 A1 : Set G,
      Section8.notation_8_10_source_data M MF (ambientDerivedSubgroup M)
        A A0 A1 ∧
      Section8.notation_8_10_source_typeP_witness M MF
        (ambientDerivedSubgroup M) A A0 A1 U W1 W2 := by
  classical
  have h92 := theorem_11_hypothesis_9_2_of_typeP_typeIIIIV
    (G := G) hM hMF hP hCond hLate
  have comm_of_eq_conjBy :
      ∀ {A B : Subgroup G} {d : G},
        A = B.conjBy d → IsMulCommutative B → IsMulCommutative A := by
    intro A B d hEq hcomm
    subst A
    apply Subgroup.map_isMulCommutative
  have normalizer_le_of_conjBy_eq :
      ∀ {A B : Subgroup G} {d : G},
        d ∈ M → B = A.conjBy d →
          Subgroup.normalizer (B : Set G) ≤ M →
            Subgroup.normalizer (A : Set G) ≤ M := by
    intro A B d hdM hEq hNormB n hn
    let a : G := d * n * d⁻¹
    have hAn : A.conjBy n = A :=
      conjBy_eq_of_mem_normalizer_local (G := G) hn
    have haNormB : a ∈ Subgroup.normalizer (B : Set G) := by
      apply mem_normalizer_of_conjBy_eq_local (G := G)
      calc
        B.conjBy a = (A.conjBy d).conjBy a := by rw [hEq]
        _ = A.conjBy (a * d) := Subgroup.conjBy_conjBy A d a
        _ = A.conjBy (d * n) := by
          congr 1
          simp [a, mul_assoc]
        _ = (A.conjBy n).conjBy d :=
          (Subgroup.conjBy_conjBy A n d).symm
        _ = A.conjBy d := by rw [hAn]
        _ = B := hEq.symm
    have haM : a ∈ M := hNormB haNormB
    have hn_eq : n = d⁻¹ * a * d := by simp [a, mul_assoc]
    rw [hn_eq]
    exact M.mul_mem (M.mul_mem (M.inv_mem hdM) haM) hdM
  have hSelected :
      (Section8.typeIIIDefinitionData M MF ∧
          IsMulCommutative U ∧ Subgroup.normalizer (U : Set G) ≤ M) ∨
        (Section8.typeIVDefinitionData M MF ∧
          ¬ IsMulCommutative U ∧ Subgroup.normalizer (U : Set G) ≤ M) := by
    rcases hLate with hIII | hIV
    · rcases h92.typeIIISource hIII with ⟨hcomm, hnorm⟩
      exact Or.inl ⟨⟨U, W1, W2, hP, hCond, hcomm, hnorm⟩, hcomm, hnorm⟩
    · rcases h92.typeIVSource hIV with ⟨hncomm, hnorm⟩
      exact Or.inr ⟨⟨U, W1, W2, hP, hCond, hncomm, hnorm⟩, hncomm, hnorm⟩
  have hNormU : Subgroup.normalizer (U : Set G) ≤ M :=
    hSelected.elim (fun h => h.2.2) (fun h => h.2.2)
  have hnotI : ¬ Section8.typeIDefinitionData M MF :=
    Section8.not_typeIDefinitionData_of_typeP_source_data hP
  have hnotII : ¬ Section8.typeIIDefinitionData M MF := by
    rintro ⟨V, V1, V2, _U1, _U0, hPV, _hVCond, _hVcomm, hVnotNorm, _hF⟩
    rcases theorem_11_exists_conj_eq_of_typeP_complements
        (G := G) (M := M) (MF := MF)
        (U := V) (W1 := V1) (W2 := V2)
        (V := U) (W1' := W1) (W2' := W2) hM hPV hP with
      ⟨d, hVconj⟩
    have hdM : (d : G) ∈ M :=
      (section15_ambientDerived_le (G := G) (M := M)) d.property
    have hUconj : U = V.conjBy (d : G)⁻¹ := by
      rw [hVconj]
      exact (Subgroup.conjBy_inv U (d : G)).symm
    exact hVnotNorm
      (normalizer_le_of_conjBy_eq (M.inv_mem hdM) hUconj hNormU)
  have hnotV : ¬ Section8.typeVDefinitionData M MF := by
    rintro ⟨V, V1, V2, hPV, hVbot, _hAlt⟩
    subst V
    rcases theorem_11_exists_conj_eq_of_typeP_complements
        (G := G) (M := M) (MF := MF)
        (U := U) (W1 := W1) (W2 := W2)
        (V := (⊥ : Subgroup G)) (W1' := V1) (W2' := V2) hM hP hPV with
      ⟨d, hUbot⟩
    exact hCond.1 (by simpa [Subgroup.conjBy] using hUbot)
  let D : Subgroup G := ambientDerivedSubgroup M
  let A : Set G := Section8.section8CentralizerUnion D D
  let A0 : Set G :=
    A ∪ section16ConjugatesOfSetBySet (section16HatW W1 W2) (M : Set G)
  let A1 : Set G := Section8.a1Set D
  have hAA1 : A = A1 := by
    dsimp [A, A1]
    ext y
    constructor
    · rintro ⟨x, hxD, hyCent⟩
      exact ⟨hyCent.1.1, hyCent.2⟩
    · intro hyD
      refine ⟨y, hyD, ?_⟩
      exact ⟨⟨hyD.1, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩,
        hyD.2⟩
  have hLateSets :
      (Section8.typeIIIDefinitionData M MF ∨
          Section8.typeIVDefinitionData M MF ∨
            Section8.typeVDefinitionData M MF) →
        A1 = section16NonidentityElements (ambientDerivedSubgroup M : Set G) ∧
          A = A1 := by
    intro _hLateSource
    exact ⟨by rfl, hAA1⟩
  rcases hSelected with hIII | hIV
  · rcases hIII with ⟨hSrcIII, hcommU, _hNormU⟩
    have hnotIV : ¬ Section8.typeIVDefinitionData M MF := by
      rintro ⟨V, V1, V2, hPV, _hVCond, hncommV, _hVNorm⟩
      rcases theorem_11_exists_conj_eq_of_typeP_complements
          (G := G) (M := M) (MF := MF)
          (U := V) (W1 := V1) (W2 := V2)
          (V := U) (W1' := W1) (W2' := W2) hM hPV hP with
        ⟨d, hVconj⟩
      exact hncommV (comm_of_eq_conjBy hVconj hcommU)
    have hChoice : Section8.msChoiceSource M MF D :=
      Or.inr (Or.inr (Or.inl
        ⟨hnotI, hnotII, hSrcIII, hnotIV, hnotV, rfl⟩))
    have hTypeSource :
        Section8.typeIIDefinitionData M MF ∨
          Section8.typeIIIDefinitionData M MF ∨
            Section8.typeIVDefinitionData M MF ∨
              Section8.typeVDefinitionData M MF :=
      Or.inr (Or.inl hSrcIII)
    refine ⟨A, A0, A1, ?_, ?_⟩
    · exact ⟨hM, hMF, hChoice, rfl, Or.inr
        ⟨U, W1, W2, hP, hTypeSource, rfl, rfl, hLateSets⟩⟩
    · exact ⟨hP, hTypeSource, rfl, rfl, hLateSets⟩
  · rcases hIV with ⟨hSrcIV, hncommU, _hNormU⟩
    have hnotIII : ¬ Section8.typeIIIDefinitionData M MF := by
      rintro ⟨V, V1, V2, hPV, _hVCond, hcommV, _hVNorm⟩
      rcases theorem_11_exists_conj_eq_of_typeP_complements
          (G := G) (M := M) (MF := MF)
          (U := U) (W1 := W1) (W2 := W2)
          (V := V) (W1' := V1) (W2' := V2) hM hP hPV with
        ⟨d, hUconj⟩
      exact hncommU (comm_of_eq_conjBy hUconj hcommV)
    have hChoice : Section8.msChoiceSource M MF D :=
      Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hnotI, hnotII, hnotIII, hSrcIV, hnotV, rfl⟩)))
    have hTypeSource :
        Section8.typeIIDefinitionData M MF ∨
          Section8.typeIIIDefinitionData M MF ∨
            Section8.typeIVDefinitionData M MF ∨
              Section8.typeVDefinitionData M MF :=
      Or.inr (Or.inr (Or.inl hSrcIV))
    refine ⟨A, A0, A1, ?_, ?_⟩
    · exact ⟨hM, hMF, hChoice, rfl, Or.inr
        ⟨U, W1, W2, hP, hTypeSource, rfl, rfl, hLateSets⟩⟩
    · exact ⟨hP, hTypeSource, rfl, rfl, hLateSets⟩

/-- The canonical PF `(10.1)` package in Types III and IV.  This is the
source construction used in PF `(11.2)`: PF `(8.10)` chooses `M_s = M'`,
PF `(8.15)` and prime-Dade subcoherence supply the full Section `(4.6)`
table, and PF `(10.10)` supplies the derived induced family. -/
public theorem theorem_11_exists_hypothesis_10_1_supported_of_typeP_typeIIIIV
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {M MF U W1 W2 : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hMF : section16MFSubgroup M MF)
    (hP : Section8.typePDefinitionData M MF U W1 W2)
    (hCond : Section8.typeIIToIVSourceCondition M U W1)
    (hLate : section16TypeIII M MF ∨ section16TypeIV M MF)
    (hW2prime : Nat.Prime (Nat.card W2)) :
    ∃ S : Finset (Section1.ClassFunction M),
      ∃ τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
        Section10.hypothesis_10_1_supported_data
          M MF W1 W2 (section16HatW W1 W2) S τ := by
  classical
  have h92 := theorem_11_hypothesis_9_2_of_typeP_typeIIIIV
    (G := G) hM hMF hP hCond hLate
  have hLateSource :
      Section8.typeIIIDefinitionData M MF ∨
        Section8.typeIVDefinitionData M MF := by
    rcases hLate with hIII | hIV
    · rcases h92.typeIIISource hIII with ⟨hcomm, hnorm⟩
      exact Or.inl ⟨U, W1, W2, hP, hCond, hcomm, hnorm⟩
    · rcases h92.typeIVSource hIV with ⟨hncomm, hnorm⟩
      exact Or.inr ⟨U, W1, W2, hP, hCond, hncomm, hnorm⟩
  have hType : Section10.typeIIIIVVData
      M MF W1 W2 (section16HatW W1 W2) := by
    refine ⟨rfl, U, hP, ?_⟩
    rcases hLate with hIII | hIV
    · rcases h92.typeIIISource hIII with ⟨hcomm, hnorm⟩
      exact Or.inl ⟨hCond, hcomm, hnorm⟩
    · rcases h92.typeIVSource hIV with ⟨hncomm, hnorm⟩
      exact Or.inr (Or.inl ⟨hCond, hncomm, hnorm⟩)
  rcases theorem_11_exists_notation_8_10_source_data_of_typeP_typeIIIIV
      (G := G) hM hMF hP hCond hLate with
    ⟨A, A0, A1, hNotation, hWitness⟩
  have hLateSource' :
      Section8.typeIIIDefinitionData M MF ∨
        Section8.typeIVDefinitionData M MF ∨
          Section8.typeVDefinitionData M MF :=
    hLateSource.elim Or.inl (fun h => Or.inr (Or.inl h))
  rcases Section8.section8Hypothesis52FullData_baseRow_of_late_notation_source_data
      hNotation hWitness hLateSource' with
    ⟨d52, hBaseRow, hA0M, hTauA0⟩
  let : Fintype d52.I := d52.instFintypeI
  let : Fintype d52.J := d52.instFintypeJ
  let : DecidableEq d52.I := d52.instDecidableEqI
  let : DecidableEq d52.J := d52.instDecidableEqJ
  let Apre : Set M := Section8.section8SubgroupSetPreimage M A
  let A0local : Set M :=
    Section4Scratch.a0Set (W2.subgroupOf M) d52.W Apre
  have hA0pre :
      Section8.section8SubgroupSetPreimage M A0 =
        Section8.section8CyclicA0Set M W1 W2 A := by
    exact Section8.theorem_8_15_subgroupSetPreimage_typeP_A0_eq
      hP hWitness.2.2.2.1
  rcases d52.fullHypothesis with
    ⟨h46, hW2K, h31, hσIso, hσVirt, hσClass, hσPrin, h22A,
      hω, h43b, h43c, h43d, h45a, h45b, hTauCyclic,
      hTauExtension, hTauIso, hTauPunctured, hTauVirtual, hBaseColumn⟩
  let deltaSignInt : d52.J → ℤ :=
    fun j => if d52.deltaSign j = 1 then 1 else -1
  have hDeltaSign :
      d52.deltaSign = fun j => (deltaSignInt j : ℂ) := by
    funext j
    rcases h43b.2.1 j with hj | hj
    · simp [deltaSignInt, hj]
    · simp [deltaSignInt, hj]
  have hW1leM : W1 ≤ M := by
    rcases hP with
      ⟨_hMF, _hW1cyc, _hW1ne, hW1Hall, _hComp, _hUle, _hUnil,
        _hNorm, _hDer, _hMFnoncyc, _hSecond, _hFit, _hFitLe, _hW2le,
        _hW2cyc, _hW2ne, _hCent, _hHat⟩
    exact hW1Hall.1
  have hW2leM : W2 ≤ M := by
    rcases hP with
      ⟨_hMF, _hW1cyc, _hW1ne, _hW1Hall, _hComp, _hUle, _hUnil,
        _hNorm, hDer, _hMFnoncyc, _hSecond, _hFit, _hFitLe, hW2le,
        _hW2cyc, _hW2ne, _hCent, _hHat⟩
    exact fun x hx =>
      (section15_ambientDerived_le (G := G) (M := M))
        (hDer.1 (hW2le hx).1)
  have hW2primeLocal : Nat.Prime (Nat.card (W2.subgroupOf M)) := by
    rw [rankThree_card_subgroupOf_eq W2 M hW2leM]
    exact hW2prime
  have hMsEq :
      (ambientDerivedSubgroup M).subgroupOf M = derivedSubgroup M :=
    section15_ambientDerived_subgroupOf_eq
  have h46der :
      Section4Scratch.hypothesis_4_6_statement
        (derivedSubgroup M) (W1.subgroupOf M) (W2.subgroupOf M)
        d52.W (derivedSubgroup M) Apre := by
    simpa [Apre, hMsEq] using h46
  have hGalois : Section10.section10BaseRowGaloisData
      d52.i0 d52.j0 d52.piChar deltaSignInt :=
    Section10.section10BaseRowGaloisData_of_hypothesis_4_6_supported_statement
      M d52.fullHypothesis hDeltaSign hW2primeLocal
  have h48 :
      Section4Scratch.theorem_4_8_statement (W2.subgroupOf M) d52.W Apre
        d52.j0 d52.omega d52.sigma d52.piChar
        (fun j => (deltaSignInt j : ℂ)) d52.tau := by
    simpa [← hDeltaSign] using hTauExtension
  have hA0sub :
      Section8.section8SubgroupSetPreimage M A0 ⊆ A0local := by
    rw [hA0pre]
    exact Section8.section8CyclicA0Set_subset_section4_a0Set
      (M := M) (W1 := W1) (W2 := W2) (A := A) (W := d52.W)
      d52.W_eq
  have hNotation10 :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 d52.W Apre A0local
        d52.i0 d52.j0 d52.piChar deltaSignInt d52.omega d52.sigma
        d52.tau := by
    refine ⟨MF, ambientDerivedSubgroup M, A, A0, A1,
      ⟨rfl, hA0sub, hNotation, d52.H_A0, hA0M,
        fun α _hα => hTauA0 α⟩,
      d52.W_eq, rfl, (by simpa [hMsEq] using h46der), hω, hσIso, hσVirt, hσPrin,
      d52.sigma_agrees_cyclicTI, ⟨d52.xChar, h45a, h45b⟩, h48,
      hTauIso, d52.sigmaM, d52.xChar, d52.H_A, d52.H_A0,
      ?_, hGalois⟩
    simpa [Apre, hMsEq, ← hDeltaSign] using d52.fullHypothesis
  rcases Section10.theorem_10_10_exists_derivedInducedFamily M with
    ⟨S, hS⟩
  have hS8 : Section8.section8InducedNonkernelFamily
      M (ambientDerivedSubgroup M) S :=
    Section10.section8InducedNonkernelFamily_of_typeP_derivedInducedFamily
      hP hS
  have h52 : Section5.hypothesis_5_2_statement S d52.tau :=
    Section8.theorem_8_15_hypothesis_5_2_of_fullData
      (by infer_instance) d52 hS8
  exact ⟨S, d52.tau, hM, hType, hS, hW1leM, hW2leM,
    sup_le hW1leM hW2leM,
    ⟨ambientDerivedSubgroup M, A, A0, A1, d52.H_A0,
      hNotation, hA0M, fun α _hα => hTauA0 α⟩,
    ⟨Apre, by
      simpa [d52.W_eq, hMsEq] using h46der⟩,
    ⟨d52.I, d52.instFintypeI, d52.instDecidableEqI,
      d52.J, d52.instFintypeJ, d52.instDecidableEqJ,
      d52.W, Apre, A0local, d52.i0, d52.j0, d52.piChar,
      deltaSignInt, d52.omega, d52.sigma, hNotation10⟩,
    h52⟩

public theorem theorem_11_9_isCyclic_of_nilpotent_cyclic_abelianization
    {U : Type*}
    [Group U]
    [Finite U] :
    Group.IsNilpotent U →
      IsCyclic (U ⧸ commutator U) →
        IsCyclic U := by
  intro hNil hcyc
  classical
  obtain ⟨xbar, hxbar⟩ := IsCyclic.exists_generator (α := U ⧸ commutator U)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator U) xbar
  let H : Subgroup U := Subgroup.zpowers x
  have hHmap_top : H.map (QuotientGroup.mk' (commutator U)) = ⊤ := by
    apply top_unique
    intro y _hy
    rw [show H.map (QuotientGroup.mk' (commutator U)) =
        Subgroup.zpowers (QuotientGroup.mk' (commutator U) x) by
      simp [H]]
    exact hxbar y
  have hHsup_comm : H ⊔ commutator U = ⊤ := by
    apply top_unique
    intro y _hy
    have hybar : QuotientGroup.mk' (commutator U) y ∈
        H.map (QuotientGroup.mk' (commutator U)) := by
      simp [hHmap_top]
    rcases Subgroup.mem_map.mp hybar with ⟨h, hhH, hhq⟩
    have hzcomm : h⁻¹ * y ∈ commutator U := by
      apply (QuotientGroup.eq_one_iff (N := commutator U) (x := h⁻¹ * y)).1
      calc
        QuotientGroup.mk' (commutator U) (h⁻¹ * y)
            = (QuotientGroup.mk' (commutator U) h)⁻¹ *
                QuotientGroup.mk' (commutator U) y := by simp
        _ = 1 := by simp [hhq]
    exact (Subgroup.mem_sup_of_normal_right (s := H) (t := commutator U) (x := y)).2
      ⟨h, hhH, h⁻¹ * y, hzcomm, by simp⟩
  have hHtop : H = ⊤ := by
    by_contra hHne
    rcases eq_top_or_exists_le_coatom H with htop | ⟨K, hKcoatom, hHK⟩
    · exact hHne htop
    · have hKnorm : K.Normal := by
        have : Group.IsNilpotent U := hNil
        exact Subgroup.NormalizerCondition.normal_of_coatom K
          (Group.normalizerCondition_of_isNilpotent (G := U)) hKcoatom
      let : K.Normal := hKnorm
      have hsimple : IsSimpleGroup (U ⧸ K) := by
        let e : Subgroup (U ⧸ K) ≃o Set.Ici K := QuotientGroup.comapMk'OrderIso K
        have hsimpleOrder : IsSimpleOrder (Set.Ici K) :=
          (Set.isSimpleOrder_Ici_iff_isCoatom (a := K)).2 hKcoatom
        let : IsSimpleOrder (Set.Ici K) := hsimpleOrder
        let : IsSimpleOrder (Subgroup (U ⧸ K)) := e.isSimpleOrder
        refine {
          toNontrivial := ?_
          eq_bot_or_eq_top_of_normal := ?_
        }
        · rw [QuotientGroup.nontrivial_iff]
          exact hKcoatom.1
        · intro L _
          simpa using (show L = ⊥ ∨ L = ⊤ from eq_bot_or_eq_top L)
      have hNilQuot : Group.IsNilpotent (U ⧸ K) := by
        have : Group.IsNilpotent U := hNil
        infer_instance
      let : IsSimpleGroup (U ⧸ K) := hsimple
      let : Group.IsNilpotent (U ⧸ K) := hNilQuot
      have hcommQuot : Std.Commutative (· * · : U ⧸ K → U ⧸ K → U ⧸ K) := by
        infer_instance
      have hcommQuot' : IsMulCommutative (U ⧸ K) := { is_comm := hcommQuot }
      have hcomm_le_K : commutator U ≤ K := by
        rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le (N := K)]
        exact hcommQuot'
      have htop_le_K : (⊤ : Subgroup U) ≤ K := by
        rw [← hHsup_comm]
        exact sup_le hHK hcomm_le_K
      exact hKcoatom.1 (eq_top_iff.mpr htop_le_K)
  rw [isCyclic_iff_exists_zpowers_eq_top]
  exact ⟨x, hHtop⟩


/-- In case `(9.7.b)`, PF `(11.6)` identifies the kernel `C` with `U'`.
The cyclic quotient supplied by `(9.7.b)` is therefore the abelianization of
the nilpotent Type-P complement, which is cyclic only when the complement
itself is cyclic. -/
public theorem theorem_11_9_complement_isCyclic_of_case_b
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.case_9_7_b_data M MF U W1 W2 H0 C p q u →
        IsCyclic U := by
  intro h11 hcaseB
  have h11Full := h11
  rcases theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨_hHp, _hUcentH0, _hH0eq, hCeqDerU⟩
  rcases hcaseB with
    ⟨_h92, _hH0MF, _hCentIn, _hpprime, _hqprime, _hpdata, _hcard,
      _hcentBy, hcyclicQuot, _hirr, _hfield, _hcop, _hdiv⟩
  rcases hcyclicQuot with ⟨_hCU, _hCnormal, hcycQuot, _hcardQuot⟩
  have hCsub_eq : C.subgroupOf U = commutator U := by
    subst C
    exact (section15_ambientDerived_subgroupOf_eq (G := G) (M := U)).trans
      (Subgroup.derivedSeries_one U)
  let e : U ⧸ C.subgroupOf U ≃* U ⧸ commutator U :=
    QuotientGroup.quotientMulEquivOfEq hCsub_eq
  have hcycAb : IsCyclic (U ⧸ commutator U) := e.isCyclic.mp hcycQuot
  have hPDef : Section8.typePDefinitionData M MF U W1 W2 :=
    theorem_11_typePDefinitionData_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11Full
  rcases hPDef with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1Hall, _hMcomp, _hUleDer, hUnil,
      _hW1norm, _hDerComp, _hMFnoncyc, _hSecond, _hFit, _hFitLe,
      _hW2le, _hW2cyc, _hW2ne, _hCent, _hNorm⟩
  exact theorem_11_9_isCyclic_of_nilpotent_cyclic_abelianization
    hUnil hcycAb

private theorem theorem_11_9_typeIII_of_case_b
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.case_9_7_b_data M MF U W1 W2 H0 C p q u →
        section16TypeIII M MF := by
  intro h11 hcaseB
  have h11Full := h11
  have hUcyc : IsCyclic U :=
    theorem_11_9_complement_isCyclic_of_case_b
      M MF H U C H0 W1 W2 S τ p q u h11Full hcaseB
  have hUcomm : IsMulCommutative U := IsCyclic.isMulCommutative
  rcases h11Full with
    ⟨_h10, _hHMF, htypeIIIIV, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  rcases htypeIIIIV with hIII | hIV
  · exact hIII
  · exact False.elim ((_hOddAnd92.2.typeIVSource hIV).1 hUcomm)

private theorem theorem_11_9_case_b_of_no_case_a
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      (∀ a : ℕ,
        Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
          Section9.case_9_7_a_pairingVanishingData MF U H0 q →
            False) →
        ∃ u : ℕ,
          u = Nat.card U / Nat.card C ∧
            case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u := by
  intro h11 hnoCaseA
  rcases theorem_11_case_9_7_split_normalized_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u, hu, hsplit⟩
  refine ⟨u, hu, ?_⟩
  rcases hsplit with hcaseA | hcaseB
  · rcases hcaseA with ⟨a, hcaseA, hpairing⟩
    exact False.elim (hnoCaseA a hcaseA hpairing)
  · simpa [case_9_7_b_for_section11] using hcaseB

/-- The PF10 orthonormality of the `ωᵢⱼ^σ` family computes the pairing with a
fixed row sum. -/
private theorem scalarProduct_sigma_row_sum_eq_ite_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (i : I)
    (k : J) :
    Section1.scalarProduct G
        (Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) (σ (ω i k)) =
      if i0 = i then 1 else 0 := by
  classical
  calc
    Section1.scalarProduct G
        (Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) (σ (ω i k)) =
        Section1.scalarProduct G
          (fun g => ∑ j : J, (σ (ω i0 j)) g) (σ (ω i k)) := by
      congr 1
      ext g
      simp
    _ = ∑ j : J, Section1.scalarProduct G (σ (ω i0 j)) (σ (ω i k)) := by
      rw [Section1.scalarProduct_fintype_sum_left]
    _ = ∑ j : J, if (i0, j) = (i, k) then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      exact
        Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
          hNotation i0 i j k
    _ = if i0 = i then (1 : ℂ) else 0 := by
      by_cases hi : i0 = i
      · subst i
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _hj hjk
          have hne : (i0, j) ≠ (i0, k) := by
            intro hpair
            exact hjk (Prod.ext_iff.mp hpair).2
          simp [hne]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      · have hne : ∀ j : J, (i0, j) ≠ (i, k) := by
          intro j hpair
          exact hi (Prod.ext_iff.mp hpair).1
        simp [hi, hne]

/-- To prove the PF `(11.9)(a)` row residual is orthogonal to
`(Irr W)^σ`, it suffices to compute the `ωᵢⱼ^σ` coefficients of
`(μ₀ - ζ)^τ` as the indicator of the base row. -/
private theorem theorem_11_9_sigma_row_orthogonality_of_tau_row_coefficients
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {ζ : Section1.ClassFunction M}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ) :
    (∀ i j,
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j)) =
        if i0 = i then 1 else 0) →
      Section10.orthogonalToSigmaIrreducibles W σ
        (τ (Section10.muColumn μ j0 - ζ) -
          Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) := by
  intro hcoeff ψ hψ
  have hNotationFull := hNotation
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, _hA0, _h46, hω, _hIso, _hVirt, _hPrin, _hσAgreeCyc, _h45, _h48, _hTauA0,
        _hFull⟩
  rcases hω.all_irreducibles ψ hψ with ⟨i, j, rfl⟩
  rw [Section5.scalarProduct_sub_left_pf53]
  rw [hcoeff i j,
    scalarProduct_sigma_row_sum_eq_ite_of_section10FourSixNotationData
      hNotationFull i j]
  ring

/-- Matrix core for PF `(11.9)(a)`: once the source proof has shown the
rectangle relation and that all non-base-row coefficients vanish, the
coefficient matrix is exactly the base-row indicator. -/
private theorem theorem_11_9_coefficients_eq_base_row_of_shape
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (a : I → J → ℂ)
    (i0 : I)
    (j0 : J) :
    a i0 j0 = 1 →
      (∃ i : I, i ≠ i0) →
        (∀ i i' j j', a i j + a i' j' = a i j' + a i' j) →
          (∀ i, i ≠ i0 → a i j0 = 0) →
            (∀ i j, i ≠ i0 → j ≠ j0 → a i j = 0) →
              ∀ i j, a i j = if i0 = i then 1 else 0 := by
  intro hbase hrow hrect hrowzero hintzero
  rcases hrow with ⟨i1, hi1⟩
  have hbase_ne : a i0 j0 ≠ 0 := by
    rw [hbase]
    norm_num
  have hshape :
      ∀ i j, a i j = if i = i0 then a i0 j0 else 0 :=
    Section3.coefficients_eq_single_row_indicator a i0 j0 hrect hbase_ne i1 hi1
      hrowzero hintzero
  intro i j
  by_cases hi : i0 = i
  · subst i
    simpa [hbase] using hshape i0 j
  · have hi' : i ≠ i0 := fun h => hi h.symm
    simpa [hi, hi'] using hshape i j

/-- Source-side base coefficient for PF `(11.9)(a)`.

This proves the character-table part of
`(μ₀ - ζ, 1_M) = 1`; the remaining transfer from `M` to `G` is the PF `(2.7)`
Dade-isometry step. -/
private theorem theorem_11_9_muColumn_sub_SHC_principal_scalarProduct_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.scalarProduct M (Section10.muColumn μ j0 - ζ)
                (Section1.principalCharacter M) =
              1 := by
  intro h11 hNotation hSHC hζ
  classical
  rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
    ⟨σM, _xChar, _H_A, _H_A0, hFull⟩
  rcases hFull with
    ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
      hFullRest⟩
  rcases hFullRest with
    ⟨hω, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
      _hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
  rcases h43b with
    ⟨_hσmap, _hsign, hμirr, hdistinct, _hind, _hSigma⟩
  have hbase :
      μ i0 j0 = Section1.principalCharacter M :=
    (Section4.proposition_4_4_base
      (W1.subgroupOf M) (W2.subgroupOf M) W I J i0 j0 ω σM μ
      (fun j => (δSign j : ℂ)) hω
      ⟨_hσmap, _hsign, hμirr, hdistinct, _hind, _hSigma⟩).2
  have hμcol_principal :
      Section1.scalarProduct M (Section10.muColumn μ j0)
          (Section1.principalCharacter M) =
        1 := by
    rw [Section10.muColumn]
    have hsum_fun :
        (∑ i : I, μ i j0) = fun x => ∑ i : I, μ i j0 x := by
      ext x
      simp
    rw [hsum_fun, Section1.scalarProduct_fintype_sum_left]
    rw [Finset.sum_eq_single i0]
    · simpa [hbase] using Section10.scalarProduct_irreducible_self (hμirr i0 j0)
    · intro i _hi_mem hi_ne
      have hpair_ne : (i, j0) ≠ (i0, j0) := by
        intro hpair
        exact hi_ne ((Prod.ext_iff.mp hpair).1)
      have hchar_ne : μ i j0 ≠ μ i0 j0 :=
        hdistinct (i, j0) (i0, j0) hpair_ne
      simpa [hbase] using
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hμirr i j0) (hμirr i0 j0) hchar_ne
    · intro hi_not
      simp at hi_not
  have hζIrr :
      Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree :
      Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζ_ne_principal :
      ζ ≠ Section1.principalCharacter M := by
    intro hζprincipal
    have hdeg_eq := congrArg Section1.degree hζprincipal
    have hprincipal_degree :
        Section1.degree (Section1.principalCharacter M) = 1 := by
      simp [Section1.degree, Section1.principalCharacter]
    rw [hζDegree, hprincipal_degree] at hdeg_eq
    rcases theorem_11_3_arithmetic_data_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11 with
      ⟨_hp, hqprime, _hpodd, _hqodd, _hpq⟩
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    have hcard_ne_one : Nat.card W1 ≠ 1 := by
      intro hcard
      exact hqprime.ne_one (by rw [hqW1, hcard])
    exact hcard_ne_one (by exact_mod_cast hdeg_eq)
  have hζ_principal :
      Section1.scalarProduct M ζ (Section1.principalCharacter M) = 0 :=
    Section1.scalarProduct_irreducibleCharacter_principal_eq_zero_of_ne
      hζIrr hζ_ne_principal
  rw [Section5.scalarProduct_sub_left_pf53, hμcol_principal, hζ_principal]
  ring

/-- Local support bridge for the PF `(2.7)` step in `(11.9)(a)`.

The residual `μ₀ - ζ` has degree zero and hence is supported on the local
`A₀` supplied by the Section 10 `(4.6)` notation. -/
private theorem theorem_11_9_muColumn_sub_SHC_supportedOn_a0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.supportedOn (Section10.muColumn μ j0 - ζ) A0 := by
  intro h11 hNotation hSHC hζ
  classical
  have hcoldeg :
      Section1.degree (Section10.muColumn μ j0) = (Nat.card W1 : ℂ) := by
    have hbase : ∀ i : I, Section1.degree (μ i j0) = (1 : ℂ) :=
      Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing hNotation
    have hdegcol :
        Section1.degree (Section10.muColumn μ j0) = (Fintype.card I : ℂ) * (1 : ℂ) :=
      Section10.degree_muColumn_eq_card_mul_of_degree_eq (μ := μ) (j := j0) hbase
    have hcardI_nat : Nat.card I = Nat.card W1 := by
      rcases h11 with ⟨h10, _hrest⟩
      exact Section10.uniformMu_card_I_eq_card_W1_of_hypothesis_10_1_supported_data h10 hNotation
    have hcardI : (Fintype.card I : ℂ) = (Nat.card W1 : ℂ) := by
      exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using hcardI_nat :
        Fintype.card I = Nat.card W1)
    simpa [hcardI] using hdegcol
  have hζdeg : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hdegzero : Section1.degree (Section10.muColumn μ j0 - ζ) = 0 := by
    change Section10.muColumn μ j0 1 - ζ 1 = 0
    have hcol1 : Section10.muColumn μ j0 1 = (Nat.card W1 : ℂ) := by
      simpa [Section1.degree] using hcoldeg
    have hζ1 : ζ 1 = (Nat.card W1 : ℂ) := by
      simpa [Section1.degree] using hζdeg
    rw [hcol1, hζ1]
    ring
  have h46 :=
    Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
      h11.1 hNotation
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, hA0, _h46Selected, _hω, _hIso, _hVirt, _hPrin, _hσAgreeCyc,
        _h45, _h48, _hTauA0,
        _hFull⟩
  have hA0punct : Section4Scratch.puncturedSet ⊆ A0 := by
    intro x hx
    rw [hA0]
    exact Section4Scratch.puncturedSet_subset_a0Set_of_hypothesis_4_6_self h46 hx
  exact Section10.supportedOn_of_degree_eq_zero_of_punctured_subset hA0punct hdegzero

/-- `μ₀ - ζ` as an explicit local `CFOn` input for the PF `(2.7)` transfer. -/
private theorem theorem_11_9_muColumn_sub_SHC_CFOn_a0_image_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section2.CFOn M (Section4Scratch.subgroupImageSet M A0)
              (Section10.muColumn μ j0 - ζ) := by
  intro h11 hNotation hSHC hζ
  classical
  have hsupp : Section1.supportedOn (Section10.muColumn μ j0 - ζ) A0 :=
    theorem_11_9_muColumn_sub_SHC_supportedOn_a0_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hμClass : ∀ i : I, Section1.IsClassFunction (μ i j0) := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        _hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
    rcases h43b with ⟨_hσmap, _hsign, hμirr, _hdistinct, _hind, _hSigma⟩
    intro i
    exact Section10.isClassFunction_of_isIrreducibleCharacterOnGroup (hμirr i j0)
  have hcolClass : Section1.IsClassFunction (Section10.muColumn μ j0) := by
    intro x g
    unfold Section10.muColumn
    simpa using Finset.sum_congr rfl (fun i _hi => hμClass i x g)
  have hζClass : Section1.IsClassFunction ζ :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup
      (theorem_11_9_SHC_irreducible_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ)
  have hclass : Section1.IsClassFunction (Section10.muColumn μ j0 - ζ) := by
    intro x g
    simp [hcolClass x g, hζClass x g]
  constructor
  · exact hclass
  · intro l hl
    rw [Section1.supportedOn_iff] at hsupp
    exact hsupp l (by
      intro hlA0
      exact hl ⟨l, hlA0, rfl⟩)


/-- In the Section 10 `(4.6)` notation, the base ambient character
`ω₀₀^σ` is the principal character of `G`. -/
private theorem theorem_11_9_sigma_base_eq_principal_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G} :
    Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      σ (ω i0 j0) = Section1.principalCharacter G := by
  intro hNotation
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, _hA0, _h46, hω, _hIso, _hVirt, hσprincipal,
        _hσAgreeCyc, _h45, _h48, _hTauA0, _hFull⟩
  calc
    σ (ω i0 j0) = σ (Section1.principalCharacter W) := by rw [hω.principal]
    _ = Section1.principalCharacter G := hσprincipal

/-- The base coefficient from PF `(11.9)(a)`, assuming the Section 10 local
`A₀` package has been identified with the Dade package that defines `τ`.

This is the exact remaining alignment needed to turn the already-proved
source-side scalar product into the ambient coefficient. -/
private theorem theorem_11_9_tau_base_coefficient_of_aligned_dade
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ)
    (A0book : Set G)
    (H_A0 : G → Subgroup G) :
    Section2.CFOn M A0book (Section10.muColumn μ j0 - ζ) →
      (hA0 : Section2.Hypothesis2 A0book M H_A0) →
        (∀ α : Section1.ClassFunction M,
          Section2.CFOn M A0book α →
            τ α = Section2.dadeTransform H_A0 hA0.subset_L α) →
          hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
            Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
              section11Subfamily (H ⊔ C) S SHC →
                ζ ∈ SHC →
                  Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                      (σ (ω i0 j0)) =
                    1 := by
  intro hbook hA0 hτ h11 hNotation hSHC hζ
  have hσprincipal :
      σ (ω i0 j0) = Section1.principalCharacter G :=
    theorem_11_9_sigma_base_eq_principal_of_section10FourSixNotationData hNotation
  have hsource :
      Section1.scalarProduct M (Section10.muColumn μ j0 - ζ)
          (Section1.principalCharacter M) =
        1 :=
    theorem_11_9_muColumn_sub_SHC_principal_scalarProduct_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  rw [hσprincipal]
  calc
    Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
        (Section1.principalCharacter G) =
        Section1.scalarProduct M (Section10.muColumn μ j0 - ζ)
          (Section1.principalCharacter M) := by
          exact theorem_11_9_scalarProduct_dade_principal_eq_source
            A0book M H_A0 τ (Section10.muColumn μ j0 - ζ) hA0 hτ hbook
    _ = 1 := hsource

/-- Source base coefficient for PF `(11.9)(a)`.

The book obtains this from PF `(2.7)`:
`((μ₀ - ζ)^τ, 1_G) = (μ₀ - ζ, 1_M) = 1`. -/
private theorem theorem_11_9_tau_base_coefficient_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                  (σ (ω i0 j0)) =
                1 := by
  intro h11 hNotation hSHC hζ _hR
  classical
  have hNotation' := hNotation
  rcases hNotation' with
    ⟨_MF, _Ms, _Abook, A0book, _A1book, hSource,
      _hW, _hA0, _h46, _h33, _hIso, _hVirt, _hPrin, _hσAgreeCyc, _h45,
        _h48, _hTauA0, _hFull⟩
  have hSource' := hSource
  rcases hSource with
    ⟨_hApre, _hA0sub, _hNotationSrc, H_A0, hA0book, hτA0book⟩
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζDegree :
      Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hbook :
      Section2.CFOn M A0book (Section10.muColumn μ j0 - ζ) :=
    Section10.theorem_10_9_baseColumnMinusXi_CFOn_A0book_of_supported
      h11.1 hNotation hSource' hζS hζDegree
  exact theorem_11_9_tau_base_coefficient_of_aligned_dade
    M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
    A0book H_A0 hbook hA0book hτA0book h11 hNotation hSHC hζ


/-- Section 10 transport form of the PF `(3.7)` rectangle vanishing: the
internal Section 3 map `σM` gives zero by PF `(3.7)`, and the Section 10
`τ`-isometry transports the pairing to the ambient coefficients. -/
private theorem theorem_11_9_tau_omegaRectangle_scalarProduct_zero_of_local_vanishesOn
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {ψ : Section1.ClassFunction M}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hψsupport :
      Section1.supportedOn ψ
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A))
    (hψclass : Section1.IsClassFunction ψ)
    (hψvanish :
      Section3.VanishesOn ψ
        (Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W)) :
    ∀ i i' j j',
      Section1.scalarProduct G (τ ψ)
          (σ (Section3.omegaRectangle W ω i i' j j')) = 0 := by
  intro i i' j j'
  classical
  let rect : Section1.ClassFunction W := Section3.omegaRectangle W ω i i' j j'
  rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
    ⟨σM, _xChar, _H_A, _H_A0, hFull⟩
  rcases hFull with
    ⟨h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
      hFullRest⟩
  rcases hFullRest with
    ⟨hω, h43b, _h43c, _h43d, _h45a, _h45b, hTauCyc, _hTauA0,
      hTauIso, _hTauPunct, _hTauVirt, _hPF39⟩
  have hrectCFOn :
      Section2.CFOn W
        (Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W) rect := by
    simpa [rect] using
      Section3.omegaRectangle_CFOn_cyclicTISet
        (W1.subgroupOf M) (W2.subgroupOf M) W I J i0 j0 ω hω i i' j j'
  have hσMagrees :
      ∀ α : Section1.ClassFunction W,
        Section2.CFOn W
          (Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W) α →
          σM α = Section1.inducedCF W α := h43b.1.2.2.1
  have hzeroM : Section1.scalarProduct M ψ (σM rect) = 0 := by
    exact Section3.scalarProduct_vanishes_rectangle_eq_zero_of_agrees
      hω hσMagrees hψclass hψvanish i i' j j'
  have hσM_rect_eq_ind : σM rect = Section1.inducedCF W rect :=
    hσMagrees rect hrectCFOn
  have hτ_rect : τ (σM rect) = σ rect := by
    rw [hσM_rect_eq_ind]
    exact hTauCyc rect hrectCFOn
  have hσMrectA0 :
      Section1.supportedOn (σM rect)
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    rw [hσM_rect_eq_ind, Section1.supportedOn_iff]
    intro x hx
    apply Section3.inducedCF_eq_zero_of_not_mem_conjugateSet_of_CFOn
      W rect hrectCFOn
    intro hxConj
    apply hx
    exact Or.inr hxConj
  have hsp :
      Section1.scalarProduct G (τ ψ) (σ rect) =
        Section1.scalarProduct M ψ (σM rect) := by
    calc
      Section1.scalarProduct G (τ ψ) (σ rect) =
          Section1.scalarProduct G (τ ψ) (τ (σM rect)) := by
            rw [hτ_rect]
      _ = Section1.scalarProduct M ψ (σM rect) := by
            have hσMrectClass :
                Section1.IsClassFunction (σM rect) := by
              rw [hσM_rect_eq_ind]
              exact Section1.inducedCF_isClassFunction W rect
            exact hTauIso ψ (σM rect) hψclass hσMrectClass
              hψsupport hσMrectA0
  exact hsp.trans hzeroM

/-- Section 10 form of the PF `(3.7)` rectangle relation for the ambient
coefficients of `τ ψ`, assuming the local source function `ψ` vanishes on the
cyclic TI set. -/
private theorem theorem_11_9_tau_coefficients_rectangle_of_local_vanishesOn
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {ψ : Section1.ClassFunction M}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hψsupport :
      Section1.supportedOn ψ
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A))
    (hψclass : Section1.IsClassFunction ψ)
    (hψvanish :
      Section3.VanishesOn ψ
        (Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W))
    (a : I → J → ℂ)
    (ha : ∀ i j, a i j = Section1.scalarProduct G (τ ψ) (σ (ω i j))) :
    ∀ i i' j j', a i j + a i' j' = a i j' + a i' j := by
  intro i i' j j'
  have hzero :=
    theorem_11_9_tau_omegaRectangle_scalarProduct_zero_of_local_vanishesOn
      hNotation hψsupport hψclass hψvanish i i' j j'
  have hcoeff :
      Section1.scalarProduct G (τ ψ) (σ (Section3.omegaRectangle W ω i i' j j')) =
        a i j + a i' j' - a i j' - a i' j := by
    rw [Section3.omegaRectangle]
    rw [map_sub, map_sub, map_add]
    rw [Section5.scalarProduct_sub_right_pf53,
      Section5.scalarProduct_sub_right_pf53,
      Section3.sp_add_right]
    rw [← ha i j, ← ha i' j', ← ha i j', ← ha i' j]
  have hsum : a i j + a i' j' - a i j' - a i' j = 0 :=
    hcoeff.symm.trans hzero
  have h := congrArg (fun z => z + a i j' + a i' j) hsum
  ring_nf at h ⊢
  exact h

/-- In the Section 10 `(4.6)` notation, a point of the local cyclic TI set is
outside `M'`. The direct-product decomposition inside `W` would otherwise put
the point in `W₂`, contradicting the cyclic-TI condition. -/
private theorem theorem_11_9_not_mem_derived_of_mem_cyclicTISet
    {G : Type u}
    [Group G]
    [Finite G]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A : Set M}
    (h46 :
      Section4Scratch.hypothesis_4_6_statement
        (derivedSubgroup M) (W1.subgroupOf M) (W2.subgroupOf M) W
        (derivedSubgroup M) A)
    {x : M}
    (hx :
      x ∈ Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W) :
    x ∉ (derivedSubgroup M : Subgroup M) := by
  intro hxD
  have hxW : x ∈ W :=
    Section3.cyclicTISet_subset (W1.subgroupOf M) (W2.subgroupOf M) W hx
  have hxW2 : x ∈ W2.subgroupOf M := by
    rcases h46 with ⟨h42, _hDnormal, hW2D, _hDD, _hcentA, _hAinD⟩
    rcases h42 with
      ⟨hsemi, _hHall, _hcyc1, _hcard1, _hcyc2, _hcard2, _hcent,
        _hW1W, _hW2W, hDirect, _hodd⟩
    rcases hDirect.mul_surjective x hxW with ⟨w1, hw1, w2, hw2, hw12⟩
    have hw2D : (w2 : M) ∈ (derivedSubgroup M : Subgroup M) :=
      hW2D hw2
    have hw1D : (w1 : M) ∈ (derivedSubgroup M : Subgroup M) := by
      have hw1eq : (w1 : M) = x * (w2 : M)⁻¹ := by
        calc
          (w1 : M) = (w1 : M) * ((w2 : M) * (w2 : M)⁻¹) := by
            simp
          _ = ((w1 : M) * (w2 : M)) * (w2 : M)⁻¹ := by
            simp [mul_assoc]
          _ = x * (w2 : M)⁻¹ := by
            rw [hw12]
      rw [hw1eq]
      exact (derivedSubgroup M).mul_mem hxD ((derivedSubgroup M).inv_mem hw2D)
    have hw1bot : (w1 : M) ∈ (⊥ : Subgroup M) := by
      have hinf :
          (w1 : M) ∈ (derivedSubgroup M : Subgroup M) ⊓ W1.subgroupOf M :=
        Subgroup.mem_inf.mpr ⟨hw1D, hw1⟩
      rw [hsemi.inf_eq_bot] at hinf
      exact hinf
    have hw1one : (w1 : M) = 1 := by
      simpa using hw1bot
    have hxeq : x = (w2 : M) := by
      calc
        x = (w1 : M) * (w2 : M) := hw12
        _ = (w2 : M) := by simp [hw1one]
    simpa [hxeq] using hw2
  exact (Section3.cyclicTISet_not_mem_right
    (W1.subgroupOf M) (W2.subgroupOf M) W hx) hxW2

/-- The base column `μ₀` is induced from `M'`, hence is supported on `M'`. -/
private theorem theorem_11_9_muColumn_base_supportedOn_derived_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M MF W1 W2 : Subgroup G}
    {V : Set G}
    {W : Subgroup M}
    {A A0 : Set M}
    {S : Finset (Section1.ClassFunction M)}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (h10 : Section10.hypothesis_10_1_supported_data M MF W1 W2 V S τ)
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ) :
    Section1.supportedOn (Section10.muColumn μ j0)
      ((derivedSubgroup M : Subgroup M) : Set M) := by
  classical
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h10 hNotation with
    ⟨_sigmaM, xChar, _H_A, _H_A0, hFull⟩
  rcases hFull with
    ⟨h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
      hFullRest⟩
  rcases hFullRest with
    ⟨_hω, _h43b, _h43c, _h43d, h45a, _h45b, _hTauCyclic,
      _hTauExtension, _hTauIso, _hTauPunctured, _hTauVirtual, _hBaseColumn⟩
  rcases h46 with ⟨_h42, hDnormal, _hW2D, _hDD, _hcentA, _hAinD⟩
  let : (derivedSubgroup M : Subgroup M).Normal := hDnormal
  have hIndSupp :
      Section1.supportedOn (Section1.inducedCF (derivedSubgroup M) (xChar j0))
        ((derivedSubgroup M : Subgroup M) : Set M) :=
    Section10.inducedCF_supportedOn_subgroup (derivedSubgroup M) (xChar j0)
  have hcol :
      Section1.inducedCF (derivedSubgroup M) (xChar j0) =
        Section10.muColumn μ j0 := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using h45a.2.2 j0
  rw [← hcol]
  exact hIndSupp

/-- Source vanishing step in PF `(11.9)(a)`: the book states that
`μ₀ - ζ` vanishes on the Section 3 cyclic TI set `V`. -/
private theorem theorem_11_9_muColumn_sub_SHC_vanishesOn_cyclicTISet_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section3.VanishesOn (Section10.muColumn μ j0 - ζ)
              (Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W) := by
  intro h11 hNotation hSHC hζ
  classical
  rcases h11 with ⟨h10, _h11rest⟩
  have h46 :=
    Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
      h10 hNotation
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hμsupp :
    Section1.supportedOn (Section10.muColumn μ j0)
        ((derivedSubgroup M : Subgroup M) : Set M) :=
    theorem_11_9_muColumn_base_supportedOn_derived_of_section10FourSixNotationData
      h10 hNotation
  have hζsupp :
      Section1.supportedOn ζ ((derivedSubgroup M : Subgroup M) : Set M) :=
    Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
      h10 hζS
  intro x hx
  have hxD :
      x ∉ (derivedSubgroup M : Subgroup M) :=
    theorem_11_9_not_mem_derived_of_mem_cyclicTISet h46 hx
  have hμzero : Section10.muColumn μ j0 x = 0 :=
    (Section1.supportedOn_iff.mp hμsupp) x hxD
  have hζzero : ζ x = 0 :=
    (Section1.supportedOn_iff.mp hζsupp) x hxD
  change Section10.muColumn μ j0 x - ζ x = 0
  rw [hμzero, hζzero]
  ring

/-- Source rectangle relation for the PF `(11.9)(a)` coefficient matrix.

This packages the ambient PF `(3.6)` decomposition of
`τ (μ₀ - ζ)` and the application of PF `(3.7)`. -/
private theorem theorem_11_9_tau_coefficients_rectangle_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              let a : I → J → ℂ :=
                fun i j =>
                  Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                    (σ (ω i j))
              ∀ i i' j j', a i j + a i' j' = a i j' + a i' j := by
  intro h11 hNotation hSHC hζ _hR
  classical
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hsupport :=
    Section10.theorem_10_9_candidate_supportedOn_primeDadeA0_supported
      h11.1 hNotation rfl hζS hζIrr hζDegree
  have hlocal :
      Section2.CFOn M (Section4Scratch.subgroupImageSet M A0)
        (Section10.muColumn μ j0 - ζ) :=
    theorem_11_9_muColumn_sub_SHC_CFOn_a0_image_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hvanish :
      Section3.VanishesOn (Section10.muColumn μ j0 - ζ)
        (Section3.cyclicTISet (W1.subgroupOf M) (W2.subgroupOf M) W) :=
    theorem_11_9_muColumn_sub_SHC_vanishesOn_cyclicTISet_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  exact theorem_11_9_tau_coefficients_rectangle_of_local_vanishesOn
    hNotation hsupport hlocal.1 hvanish
    (fun i j =>
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j)))
    (fun _ _ => rfl)

/-- If the coefficient matrix of `ψ` is exactly the base-column indicator, then
`ψ - ∑ᵢ ωᵢ₀^σ` is orthogonal to the transformed irreducibles. -/
private theorem theorem_11_9_orthogonalToFinset_of_base_column_coefficients
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {R : Finset (Section1.ClassFunction G)}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (hR : transformedIrreducibleFamily R σ)
    (ψ : Section1.ClassFunction G)
    (a : I → J → ℂ)
    (ha : ∀ i j, a i j = Section1.scalarProduct G ψ (σ (ω i j)))
    (hcol : ∀ i, a i j0 = 1)
    (hzero : ∀ i j, j ≠ j0 → a i j = 0) :
    Section5.orthogonalToFinset R
      (ψ - Finset.sum Finset.univ (fun i : I => σ (ω i j0))) := by
  intro φ hφ
  classical
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, _hA0, _h46, hω, _hIso, _hVirt, _hPrin, _hσAgreeCyc, _h45, _h48, _hTauA0,
        _hFull⟩
  rcases (hR φ).mp hφ with ⟨η, hη, rfl⟩
  rcases hω.all_irreducibles η hη with ⟨p, k, rfl⟩
  have hsum :
      Section1.scalarProduct G
          (Finset.sum Finset.univ (fun i : I => σ (ω i j0))) (σ (ω p k)) =
        if k = j0 then 1 else 0 := by
    have hsumfun :
        ((∑ i : I, σ (ω i j0) : Section1.ClassFunction G)) =
          fun g => ∑ i : I, σ (ω i j0) g := by
      ext g
      simp
    rw [hsumfun, Section1.scalarProduct_fintype_sum_left]
    simp_rw [Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
      ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource, _hW, _hA0, _h46, hω,
        _hIso, _hVirt, _hPrin, _hσAgreeCyc, _h45, _h48, _hTauA0, _hFull⟩]
    by_cases hk : k = j0
    · rw [ite_eq_left hk]
      calc
        (∑ i : I, if (i, j0) = (p, k) then (1 : ℂ) else 0) =
            if (p, j0) = (p, k) then (1 : ℂ) else 0 := by
          refine Finset.sum_eq_single (s := Finset.univ) (a := p)
            (f := fun i : I => if (i, j0) = (p, k) then (1 : ℂ) else 0) ?_ ?_
          · intro i _hi hip
            have hp : (i, j0) ≠ (p, k) := by
              intro hpair
              exact hip (congrArg Prod.fst hpair)
            simp [hp]
          · intro hp
            exact (hp (Finset.mem_univ p)).elim
        _ = 1 := by simp [hk]
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero ?_
      intro i _hi
      have hp : (i, j0) ≠ (p, k) := by
        intro hpair
        exact hk ((congrArg Prod.snd hpair).symm)
      simp [hp]
  have ha_indicator : a p k = if k = j0 then 1 else 0 := by
    by_cases hk : k = j0
    · simp [hk, hcol p]
    · simp [hk, hzero p k hk]
  rw [Section5.scalarProduct_sub_left_pf53, ← ha p k, hsum, ha_indicator]
  by_cases hk : k = j0 <;> simp [hk]

/-- Axis/rectangle algebra for the temporary `a₁₀ ≠ 0` branch in PF `(11.9)(a)`.

Once the source norm inequality has identified `a₁₁ = 0` and `a₀₁ = 0` in the
temporary branch, the base coefficient and rectangle relation first force
`a₁₀ = 1`; then the Galois axis constancy and rectangle relation force the whole
coefficient matrix to be the base-column indicator. -/
private theorem theorem_11_9_base_column_indicator_of_axis_seed_nonzero
    {I J : Type*}
    [DecidableEq I]
    [DecidableEq J]
    (a : I → J → ℂ)
    (i0 i1 : I)
    (j0 j1 : J) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        a i0 j0 = 1 →
          (∀ i i' j j', a i j + a i' j' = a i j' + a i' j) →
            (∀ i, i ≠ i0 → a i j0 = a i1 j0) →
              (∀ j, j ≠ j0 → a i0 j = a i0 j1) →
                a i1 j1 = 0 →
                  (a i1 j0 ≠ 0 → a i0 j1 = 0) →
                  a i1 j0 ≠ 0 →
                    (∀ i, a i j0 = 1) ∧
                      ∀ i j, j ≠ j0 → a i j = 0 := by
  intro hi1 _hj1 hbase hrect hcolConst hrowConst hdiagSeed hrowSeedOfNonzero hne
  have hrowSeedZero : a i0 j1 = 0 := hrowSeedOfNonzero hne
  have hcolSeedOne : a i1 j0 = 1 := by
    have h := hrect i1 i0 j1 j0
    rw [hdiagSeed, hbase, hrowSeedZero] at h
    simpa using h.symm
  have hcol : ∀ i, a i j0 = 1 := by
    intro i
    by_cases hi : i = i0
    · simpa [hi] using hbase
    · exact (hcolConst i hi).trans hcolSeedOne
  have hrow : ∀ j, j ≠ j0 → a i0 j = 0 := by
    intro j hj
    exact (hrowConst j hj).trans hrowSeedZero
  refine ⟨hcol, ?_⟩
  intro i j hj
  by_cases hi : i = i0
  · simpa [hi] using hrow j hj
  · have h := hrect i i0 j j0
    rw [hcol i, hcol i0, hrow j hj] at h
    have h' := congrArg (fun z : ℂ => z - 1) h
    ring_nf at h'
    exact h'

/-- Norm arithmetic in PF `(11.9)(a)`.

Once the source proof supplies integer witnesses for the three seed
coefficients and the displayed norm bound, the non-base/non-base seed vanishes;
under the temporary `a10 != 0` branch the base-row seed also vanishes. -/
private theorem theorem_11_9_axis_norm_seed_of_integer_bound
    (p q : ℕ) (a10 a01 a11 : ℂ) :
    Nat.Prime p → Odd p → Nat.Prime q →
      (∃ z : ℤ, a10 = (z : ℂ)) →
      (∃ z : ℤ, a01 = (z : ℂ)) →
      (∃ z : ℤ, a11 = (z : ℂ)) →
      (1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq a10 +
          ((p - 1 : ℕ) : ℝ) * Complex.normSq a01 +
          (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) * Complex.normSq a11 ≤
        (q : ℝ)) →
      a11 = 0 ∧ (a10 ≠ 0 → a01 = 0) := by
  intro hp hoddp hq h10int h01int h11int hbound
  have hpne2 : p ≠ 2 := by
    intro hp2
    subst p
    rcases hoddp with ⟨k, hk⟩
    omega
  have hp_sub2_nat : 2 ≤ p - 1 := by
    have hp2le : 2 ≤ p := hp.two_le
    omega
  have hq1 : 1 ≤ q := by
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hq_sub_pos_nat : 0 < q - 1 :=
    Nat.sub_pos_of_lt hq.one_lt
  have hq_base : (1 : ℝ) + ((q - 1 : ℕ) : ℝ) = (q : ℝ) := by
    rw [Nat.cast_sub hq1]
    norm_num
  have hp_sub2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast hp_sub2_nat
  have hp_sub_nonneg : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le (p - 1))
  have hq_sub_nonneg : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le (q - 1))
  have hq_sub_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hq_sub_pos_nat
  have hpq_sub_lower :
      (q : ℝ) < 1 + (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    rw [← hq_base]
    nlinarith
  have h10_nonneg : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * Complex.normSq a10 :=
    mul_nonneg hq_sub_nonneg (Complex.normSq_nonneg a10)
  have h01_nonneg : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * Complex.normSq a01 :=
    mul_nonneg hp_sub_nonneg (Complex.normSq_nonneg a01)
  have h11zero : a11 = 0 := by
    rcases h11int with ⟨z11, hz11⟩
    by_contra hne
    have hz11ne : (z11 : ℂ) ≠ 0 := by
      intro hz
      exact hne (by simpa [hz11] using hz)
    have hnorm11 : (1 : ℝ) ≤ Complex.normSq (z11 : ℂ) :=
      one_le_normSq_intCast_of_ne_zero z11 hz11ne
    have h11term_lower :
        (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) ≤
          (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
            Complex.normSq (z11 : ℂ) := by
      have hcoef_nonneg :
          (0 : ℝ) ≤ (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.zero_le ((p - 1) * (q - 1)))
      nlinarith
    have hbound' :
        1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq a10 +
            ((p - 1 : ℕ) : ℝ) * Complex.normSq a01 +
            (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
              Complex.normSq (z11 : ℂ) ≤
          (q : ℝ) := by
      simpa [hz11] using hbound
    nlinarith [h10_nonneg, h01_nonneg, h11term_lower, hpq_sub_lower, hbound']
  refine ⟨h11zero, ?_⟩
  intro h10ne
  rcases h10int with ⟨z10, hz10⟩
  rcases h01int with ⟨z01, hz01⟩
  by_contra h01ne
  have hz10ne : (z10 : ℂ) ≠ 0 := by
    intro hz
    exact h10ne (by simpa [hz10] using hz)
  have hz01ne : (z01 : ℂ) ≠ 0 := by
    intro hz
    exact h01ne (by simpa [hz01] using hz)
  have hnorm10 : (1 : ℝ) ≤ Complex.normSq (z10 : ℂ) :=
    one_le_normSq_intCast_of_ne_zero z10 hz10ne
  have hnorm01 : (1 : ℝ) ≤ Complex.normSq (z01 : ℂ) :=
    one_le_normSq_intCast_of_ne_zero z01 hz01ne
  have h10term_lower :
      ((q - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) *
        Complex.normSq (z10 : ℂ) := by
    nlinarith [hq_sub_nonneg, hnorm10]
  have h01term_lower :
      ((p - 1 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) *
        Complex.normSq (z01 : ℂ) := by
    nlinarith [hp_sub_nonneg, hnorm01]
  have h11term_nonneg :
      (0 : ℝ) ≤ (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
        Complex.normSq a11 := by
    exact mul_nonneg
      (by exact_mod_cast (Nat.zero_le ((p - 1) * (q - 1))))
      (Complex.normSq_nonneg a11)
  have hbound' :
      1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq (z10 : ℂ) +
          ((p - 1 : ℕ) : ℝ) * Complex.normSq (z01 : ℂ) +
          (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) * Complex.normSq a11 ≤
        (q : ℝ) := by
    simpa [hz10, hz01] using hbound
  nlinarith [h10term_lower, h01term_lower, h11term_nonneg, hp_sub2, hq_base, hbound']

private theorem theorem_11_9_weightedFamilySum_virtual_of_int_coeff
    {G : Type u}
    [Group G]
    [Finite G]
    {ι : Type*}
    [Fintype ι]
    (w : ι → ℂ)
    (χ : ι → Section1.ClassFunction G)
    (hw : ∀ i, ∃ z : ℤ, w i = (z : ℂ))
    (hχ : ∀ i, Theory.Character.IsVirtualCharacter (χ i)) :
    Theory.Character.IsVirtualCharacter (Section1.weightedFamilySum w χ) := by
  classical
  have hsum : Section1.weightedFamilySum w χ = ∑ i : ι, w i • χ i := by
    have huniv : @Finset.univ ι (Fintype.ofFinite ι) = (Finset.univ : Finset ι) := by
      ext i
      simp
    ext g
    simp [Section1.weightedFamilySum, huniv]
  rw [hsum]
  refine Section5.isVirtualCharacter_finset_sum_pf56
    (G := G) (s := (Finset.univ : Finset ι))
    (fun i => w i • χ i) ?_
  intro i _hi
  rcases hw i with ⟨z, hz⟩
  simpa [hz] using
    Section10.isVirtualCharacter_intCast_smul_sec10 (G := G) (χ := χ i) z (hχ i)

private theorem theorem_11_9_muColumn_virtual_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (j : J) :
    Theory.Character.IsVirtualCharacter (Section10.muColumn μ j) := by
  classical
  have hμirr : ∀ i j, Section1.IsIrreducibleCharacterOnGroup (μ i j) := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        _hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
    exact h43b.2.2.1
  have hsum :
      Theory.Character.IsVirtualCharacter (∑ i : I, μ i j) := by
    refine Section5.isVirtualCharacter_finset_sum_pf56
      (G := M) (s := (Finset.univ : Finset I)) (fun i => μ i j) ?_
    intro i _hi
    exact Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup (hμirr i j)
  simpa [Section10.muColumn] using hsum

private theorem theorem_11_9_tau_muColumn_sub_SHC_virtual_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Theory.Character.IsVirtualCharacter (τ (Section10.muColumn μ j0 - ζ)) := by
  intro h11 hNotation hSHC hζ
  classical
  have hcolVirt :
      Theory.Character.IsVirtualCharacter (Section10.muColumn μ j0) :=
    theorem_11_9_muColumn_virtual_of_section10FourSixNotationData hNotation j0
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζVirt : Theory.Character.IsVirtualCharacter ζ :=
    Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
      hζIrr
  have hsourceVirt :
      Theory.Character.IsVirtualCharacter (Section10.muColumn μ j0 - ζ) :=
    Section3.isVirtualCharacter_sub hcolVirt hζVirt
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hsuppA0 :=
    Section10.theorem_10_9_candidate_supportedOn_primeDadeA0_supported
      h11.1 hNotation rfl hζS hζIrr hζDegree
  have hTauVirt :
      Section4Scratch.tau_maps_primeDadeA0_to_virtual_statement
        (W1.subgroupOf M) (W2.subgroupOf M) W A τ := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, _h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        _hTauIso, _hTauPunctured, hTauVirt, _hPF39⟩
    exact hTauVirt
  exact hTauVirt (Section10.muColumn μ j0 - ζ) hsourceVirt hsuppA0

private theorem theorem_11_9_sigma_omega_virtual_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (i : I)
    (j : J) :
    Theory.Character.IsVirtualCharacter (σ (ω i j)) := by
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, _hA0, _h46, hω, _hIso, hVirt, _hPrin, _hσAgreeCyc, _h45, _h48, _hTauA0,
        _hFull⟩
  exact hVirt (ω i j)
    (Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup (hω.irreducible i j))

private theorem theorem_11_9_tau_sigma_omega_scalarProduct_int_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ)
    (i : I)
    (j : J) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            ∃ z : ℤ,
              Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j)) =
                (z : ℂ) := by
    intro h11 hNotation hSHC hζ
    exact Section2.scalarProduct_isVirtualCharacter_eq_int
      (theorem_11_9_tau_muColumn_sub_SHC_virtual_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ)
      (theorem_11_9_sigma_omega_virtual_of_section10FourSixNotationData
        hNotation i j)

private theorem theorem_11_9_cfNormSq_ge_one_of_ne_zero_virtual
    {G : Type u}
    [Group G]
    [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Theory.Character.IsVirtualCharacter χ)
    (hne : χ ≠ 0) :
    1 ≤ Section5.cfNormSq χ := by
  classical
  rcases Section2.scalarProduct_isVirtualCharacter_eq_int hχ hχ with ⟨z, hz⟩
  have hnormInt : Section5.cfNormSq χ = (z : ℝ) := by
    unfold Section5.cfNormSq
    rw [hz]
    simp
  have hz_nonneg : 0 ≤ z := by
    have hzR : (0 : ℝ) ≤ (z : ℝ) := by
      simpa [hnormInt] using Section5.cfNormSq_nonneg χ
    exact_mod_cast hzR
  by_cases hz0 : z = 0
  · have hnorm0 : Section5.cfNormSq χ = 0 := by
      simp [hnormInt, hz0]
    exact False.elim (hne (Section5.cfNormSq_eq_zero hnorm0))
  · have hz_one : 1 ≤ z := by omega
    have hz_oneR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_one
    simpa [hnormInt] using hz_oneR

private theorem theorem_11_9_tau_projection_residual_virtual_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Theory.Character.IsVirtualCharacter
              (τ (Section10.muColumn μ j0 - ζ) -
                Section1.weightedFamilySum
                  (fun x : I × J =>
                    Section1.scalarProduct G
                      (τ (Section10.muColumn μ j0 - ζ)) (σ (ω x.1 x.2)))
                  (fun x : I × J => σ (ω x.1 x.2))) := by
  intro h11 hNotation hSHC hζ
  classical
  have hψ :
      Theory.Character.IsVirtualCharacter (τ (Section10.muColumn μ j0 - ζ)) :=
    theorem_11_9_tau_muColumn_sub_SHC_virtual_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hproj :
      Theory.Character.IsVirtualCharacter
        (Section1.weightedFamilySum
          (fun x : I × J =>
            Section1.scalarProduct G
              (τ (Section10.muColumn μ j0 - ζ)) (σ (ω x.1 x.2)))
          (fun x : I × J => σ (ω x.1 x.2))) := by
    refine theorem_11_9_weightedFamilySum_virtual_of_int_coeff
      (G := G)
      (w := fun x : I × J =>
        Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω x.1 x.2)))
      (χ := fun x : I × J => σ (ω x.1 x.2)) ?_ ?_
    · intro x
      exact theorem_11_9_tau_sigma_omega_scalarProduct_int_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        x.1 x.2 h11 hNotation hSHC hζ
    · intro x
      exact theorem_11_9_sigma_omega_virtual_of_section10FourSixNotationData
        hNotation x.1 x.2
  exact Section3.isVirtualCharacter_sub hψ hproj

/-- Finite-sum algebra for the displayed PF `(11.9)(a)` norm expression.

If the base coefficient is `1`, the coefficient matrix satisfies the PF `(3.7)`
rectangle relation, and both non-base axes are constant, then the displayed
four-term norm expression is bounded by the total coefficient norm. -/
private theorem theorem_11_9_axis_displayed_norm_bound_of_total_coeff_bound
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (a : I → J → ℂ)
    (i0 i1 : I)
    (j0 j1 : J)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        Fintype.card I = q →
          Fintype.card J = p →
            a i0 j0 = 1 →
              (∀ i i' j j', a i j + a i' j' = a i j' + a i' j) →
                (∀ i, i ≠ i0 → a i j0 = a i1 j0) →
                  (∀ j, j ≠ j0 → a i0 j = a i0 j1) →
                    (∑ x : I × J, Complex.normSq (a x.1 x.2)) ≤ (q : ℝ) →
                      1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) +
                          ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) +
                          (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
                            Complex.normSq (a i1 j1) ≤
                        (q : ℝ) := by
  intro _hi1 _hj1 hIcard hJcard hbase hrect hcolConst hrowConst htotal
  classical
  let f : I → J → ℝ := fun i j => Complex.normSq (a i j)
  have hcellConst : ∀ i j, i ≠ i0 → j ≠ j0 → a i j = a i1 j1 := by
    intro i j hi hj
    have hseed : a i1 j1 + 1 = a i1 j0 + a i0 j1 := by
      simpa [hbase] using hrect i1 i0 j1 j0
    have hcell : a i j + 1 = a i1 j0 + a i0 j1 := by
      simpa [hbase, hcolConst i hi, hrowConst j hj] using hrect i i0 j j0
    have h := hcell.trans hseed.symm
    have h' := congrArg (fun z : ℂ => z - 1) h
    ring_nf at h'
    exact h'
  have hpair_sum :
      (∑ x : I × J, Complex.normSq (a x.1 x.2)) = ∑ i : I, ∑ j : J, f i j := by
    dsimp [f]
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
  have hsplit_inner : ∀ i : I,
      (∑ j : J, f i j) = (Finset.univ.erase j0).sum (fun j => f i j) + f i j0 := by
    intro i
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset J))
      (f := fun j => f i j) (a := j0) (by simp)
    exact h.symm
  have hsplit_outer :
      (∑ i : I, ∑ j : J, f i j) =
        (∑ j : J, f i0 j) +
          (Finset.univ.erase i0).sum (fun i => ∑ j : J, f i j) := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset I))
      (f := fun i => ∑ j : J, f i j) (a := i0) (by simp)
    rw [← h]
    abel
  have hsum_expand :
      (∑ i : I, ∑ j : J, f i j) =
        f i0 j0 +
          (Finset.univ.erase j0).sum (fun j => f i0 j) +
          (Finset.univ.erase i0).sum (fun i => f i j0) +
          (Finset.univ.erase i0).sum (fun i =>
            (Finset.univ.erase j0).sum (fun j => f i j)) := by
    rw [hsplit_outer]
    rw [hsplit_inner i0]
    simp_rw [hsplit_inner]
    rw [Finset.sum_add_distrib]
    abel
  have hcardIerase : (Finset.univ.erase i0).card = q - 1 := by
    rw [Finset.card_erase_of_mem (by simp : i0 ∈ (Finset.univ : Finset I))]
    simp [hIcard]
  have hcardJerase : (Finset.univ.erase j0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (by simp : j0 ∈ (Finset.univ : Finset J))]
    simp [hJcard]
  have hcolSum :
      (Finset.univ.erase i0).sum (fun i => f i j0) =
        ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) := by
    calc
      (Finset.univ.erase i0).sum (fun i => f i j0) =
          (Finset.univ.erase i0).sum (fun _i => Complex.normSq (a i1 j0)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hine : i ≠ i0 := (Finset.mem_erase.mp hi).1
            simp [f, hcolConst i hine]
      _ = ((Finset.univ.erase i0).card : ℝ) * Complex.normSq (a i1 j0) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) := by
            rw [hcardIerase]
  have hrowSum :
      (Finset.univ.erase j0).sum (fun j => f i0 j) =
        ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) := by
    calc
      (Finset.univ.erase j0).sum (fun j => f i0 j) =
          (Finset.univ.erase j0).sum (fun _j => Complex.normSq (a i0 j1)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
            simp [f, hrowConst j hjne]
      _ = ((Finset.univ.erase j0).card : ℝ) * Complex.normSq (a i0 j1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) := by
            rw [hcardJerase]
  have hblockSum :
      (Finset.univ.erase i0).sum (fun i =>
            (Finset.univ.erase j0).sum (fun j => f i j)) =
        (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) * Complex.normSq (a i1 j1) := by
    calc
      (Finset.univ.erase i0).sum (fun i =>
            (Finset.univ.erase j0).sum (fun j => f i j)) =
          (Finset.univ.erase i0).sum (fun i =>
            (Finset.univ.erase j0).sum (fun _j => Complex.normSq (a i1 j1))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hine : i ≠ i0 := (Finset.mem_erase.mp hi).1
            have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
            simp [f, hcellConst i j hine hjne]
      _ = ((Finset.univ.erase i0).card : ℝ) *
            (((Finset.univ.erase j0).card : ℝ) * Complex.normSq (a i1 j1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
            Complex.normSq (a i1 j1) := by
            rw [hcardIerase, hcardJerase, Nat.cast_mul]
            ring
  have hdisplay_le_total :
      1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) +
          ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) +
          (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
            Complex.normSq (a i1 j1) ≤
        ∑ x : I × J, Complex.normSq (a x.1 x.2) := by
    rw [hpair_sum, hsum_expand, hrowSum, hcolSum, hblockSum]
    dsimp [f]
    rw [hbase]
    norm_num [Complex.normSq]
    ring_nf
    exact le_rfl
  exact le_trans hdisplay_le_total htotal

/-- Equality of two finite orthonormal expansions identifies their
coefficients. This is the formal extraction step needed after the PF
`(11.9)(a)` Galois argument gives equality of projected sums. -/
private theorem theorem_11_9_weightedFamilySum_coeff_eq_of_orthonormal
    {G ι : Type*}
    [Group G]
    [Finite G]
    [Fintype ι]
    [DecidableEq ι]
    (w v : ι → ℂ)
    (χ : ι → Section1.ClassFunction G)
    (horth : ∀ i j : ι,
      Section1.scalarProduct G (χ i) (χ j) = if i = j then 1 else 0)
    (h : Section1.weightedFamilySum w χ = Section1.weightedFamilySum v χ)
    (i : ι) :
    w i = v i := by
  have hsp := congrArg (fun φ => Section1.scalarProduct G φ (χ i)) h
  simpa [
    Section1.scalarProduct_weightedFamilySum_left_orthonormal w χ horth i,
    Section1.scalarProduct_weightedFamilySum_left_orthonormal v χ horth i] using hsp

/-- Specialized coefficient extraction for the Section 10 projected basis
`ωᵢⱼ^σ`. -/
private theorem theorem_11_9_tau_projection_coeff_eq_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (w v : I × J → ℂ)
    (h :
      Section1.weightedFamilySum w (fun x : I × J => σ (ω x.1 x.2)) =
        Section1.weightedFamilySum v (fun x : I × J => σ (ω x.1 x.2)))
    (x : I × J) :
    w x = v x := by
  classical
  let χ : I × J → Section1.ClassFunction G := fun x => σ (ω x.1 x.2)
  have horth : ∀ x y : I × J,
      Section1.scalarProduct G (χ x) (χ y) = if x = y then 1 else 0 := by
    intro x y
    rcases x with ⟨i, j⟩
    rcases y with ⟨i', j'⟩
    dsimp [χ]
    simpa using
      Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
        hNotation i i' j j'
  exact theorem_11_9_weightedFamilySum_coeff_eq_of_orthonormal
    w v χ horth (by simpa [χ] using h) x

/-- In the Section 10 notation, the projected PF `(11.9)(a)` norm is exactly the
sum of squared coefficient norms against the orthonormal family
`ωᵢⱼ^σ`. -/
private theorem theorem_11_9_tau_projection_cfNormSq_eq_coeff_normSq_sum_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (Y : Section1.ClassFunction G) :
    Section5.cfNormSq
        (Section1.weightedFamilySum
          (fun x : I × J => Section1.scalarProduct G Y (σ (ω x.1 x.2)))
          (fun x : I × J => σ (ω x.1 x.2))) =
      ∑ x : I × J, Complex.normSq (Section1.scalarProduct G Y (σ (ω x.1 x.2))) := by
  classical
  let χ : I × J → Section1.ClassFunction G := fun x => σ (ω x.1 x.2)
  have horth : ∀ x y : I × J,
      Section1.scalarProduct G (χ x) (χ y) = if x = y then 1 else 0 := by
    intro x y
    rcases x with ⟨i, j⟩
    rcases y with ⟨i', j'⟩
    dsimp [χ]
    simpa using
      Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
        hNotation i i' j j'
  simpa [χ] using
    Section10.cfNormSq_weightedFamilySum_orthonormal_eq_sum_normSq_pf105
      (fun x : I × J => Section1.scalarProduct G Y (σ (ω x.1 x.2))) χ horth

/-- The orthogonal projection onto a finite orthonormal family leaves an
orthogonal residual. -/
private theorem theorem_11_9_weighted_projection_residual_orthogonal
    {G ι : Type*}
    [Group G]
    [Finite G]
    [Fintype ι]
    [DecidableEq ι]
    (Y : Section1.ClassFunction G)
    (χ : ι → Section1.ClassFunction G)
    (horth : ∀ i j : ι,
      Section1.scalarProduct G (χ i) (χ j) = if i = j then 1 else 0)
    (i : ι) :
    Section1.scalarProduct G
        (Y -
          Section1.weightedFamilySum
            (fun x : ι => Section1.scalarProduct G Y (χ x)) χ)
        (χ i) =
      0 := by
  rw [Section5.scalarProduct_sub_left_pf53]
  rw [Section1.scalarProduct_weightedFamilySum_left_orthonormal
    (fun x : ι => Section1.scalarProduct G Y (χ x)) χ horth i]
  ring

/-- If the orthogonal complement to the projection has norm at least `1` and
the whole vector has norm `q + 1`, the projected part has norm at most `q`. -/
private theorem theorem_11_9_cfNormSq_weighted_projection_le_of_norm_gap
    {G ι : Type*}
    [Group G]
    [Finite G]
    [Fintype ι]
    [DecidableEq ι]
    (Y : Section1.ClassFunction G)
    (χ : ι → Section1.ClassFunction G)
    (q : ℕ)
    (horth : ∀ i j : ι,
      Section1.scalarProduct G (χ i) (χ j) = if i = j then 1 else 0) :
    Section5.cfNormSq Y = (q : ℝ) + 1 →
      1 ≤
        Section5.cfNormSq
          (Y -
            Section1.weightedFamilySum
              (fun x : ι => Section1.scalarProduct G Y (χ x)) χ) →
        Section5.cfNormSq
            (Section1.weightedFamilySum
              (fun x : ι => Section1.scalarProduct G Y (χ x)) χ) ≤
          (q : ℝ) := by
  intro hYnorm hgap
  classical
  let P : Section1.ClassFunction G :=
    Section1.weightedFamilySum
      (fun x : ι => Section1.scalarProduct G Y (χ x)) χ
  let C : Section1.ClassFunction G := Y - P
  have hCorth : ∀ i : ι, Section1.scalarProduct G C (χ i) = 0 := by
    intro i
    dsimp [C, P]
    exact theorem_11_9_weighted_projection_residual_orthogonal Y χ horth i
  have hCP : Section1.scalarProduct G C P = 0 := by
    dsimp [P]
    rw [Section1.scalarProduct_weightedFamilySum_right]
    simp [hCorth]
  have hPC : Section1.scalarProduct G P C = 0 := by
    simpa [Section1.scalarProduct_star_swap] using congrArg star hCP
  have hYeq : Y = P + C := by
    ext g
    simp [C, P, sub_eq_add_neg]
  have hnorm :
      Section5.cfNormSq Y = Section5.cfNormSq P + Section5.cfNormSq C := by
    rw [hYeq]
    exact Section5.cfNormSq_add_eq_add_of_orthogonal hPC hCP
  have hsum :
      Section5.cfNormSq P + Section5.cfNormSq C = (q : ℝ) + 1 := by
    rw [← hnorm, hYnorm]
  nlinarith

/-- Section 10 specialization of the projection norm bound used in PF
`(11.9)(a)`. -/
private theorem theorem_11_9_tau_projection_cfNormSq_le_of_norm_gap_of_section10FourSixNotationData
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I}
    {j0 : J}
    {μ : I → J → Section1.ClassFunction M}
    {δSign : J → ℤ}
    {ω : I → J → Section1.ClassFunction W}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ)
    (Y : Section1.ClassFunction G)
    (q : ℕ) :
    Section5.cfNormSq Y = (q : ℝ) + 1 →
      1 ≤
        Section5.cfNormSq
          (Y -
            Section1.weightedFamilySum
              (fun x : I × J => Section1.scalarProduct G Y (σ (ω x.1 x.2)))
              (fun x : I × J => σ (ω x.1 x.2))) →
        Section5.cfNormSq
            (Section1.weightedFamilySum
              (fun x : I × J => Section1.scalarProduct G Y (σ (ω x.1 x.2)))
              (fun x : I × J => σ (ω x.1 x.2))) ≤
          (q : ℝ) := by
  classical
  let χ : I × J → Section1.ClassFunction G := fun x => σ (ω x.1 x.2)
  have horth : ∀ x y : I × J,
      Section1.scalarProduct G (χ x) (χ y) = if x = y then 1 else 0 := by
    intro x y
    rcases x with ⟨i, j⟩
    rcases y with ⟨i', j'⟩
    dsimp [χ]
    simpa using
      Section10.scalarProduct_sigma_omega_eq_pair_ite_of_section10FourSixNotationSupportedData
        hNotation i i' j j'
  simpa [χ] using
    theorem_11_9_cfNormSq_weighted_projection_le_of_norm_gap Y χ q horth

/-- The source norm of `τ (μ₀ - ζ)` in PF `(11.9)(a)`.

The source-side norm is `q + 1`: the base column `μ₀` is a sum of the `q`
base-column irreducibles, while `ζ ∈ S(HC)` has degree `q` and is orthogonal
to every degree-one base-column constituent. The local Section 4 `A₀`
isometry transports this norm through `τ`. -/
private theorem theorem_11_9_tau_muColumn_sub_SHC_cfNormSq_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section5.cfNormSq (τ (Section10.muColumn μ j0 - ζ)) =
              (q : ℝ) + 1 := by
  intro h11 hNotation hSHC hζ
  classical
  let α : Section1.ClassFunction M := Section10.muColumn μ j0 - ζ
  have hμirr : ∀ i j, Section1.IsIrreducibleCharacterOnGroup (μ i j) := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        _hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
    exact h43b.2.2.1
  have hdistinct :
      ∀ x y : I × J, x ≠ y → μ x.1 x.2 ≠ μ y.1 y.2 := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        _hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
    exact h43b.2.2.2.1
  have hcardI : Fintype.card I = q := by
    rcases h11 with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    have hcard : Nat.card I = q := by
      calc
        Nat.card I = Nat.card W1 :=
          Section10.uniformMu_card_I_eq_card_W1_of_hypothesis_10_1_supported_data h10 hNotation
        _ = q := hqW1.symm
    simpa [Nat.card_eq_fintype_card] using hcard
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (q : ℂ) := by
    have hζDegreeW1 :
        Section1.degree ζ = (Nat.card W1 : ℂ) :=
      theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
        M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    rw [hζDegreeW1, hqW1]
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨_hp, hqprime, _hpodd, _hqodd, _hpq⟩
  have hμζ_entry :
      ∀ i : I, Section1.scalarProduct M (μ i j0) ζ = 0 := by
    intro i
    have hμDegree : Section1.degree (μ i j0) = (1 : ℂ) :=
      Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing hNotation i
    have hne : μ i j0 ≠ ζ := by
      intro hμζ
      have hdeg := congrArg Section1.degree hμζ
      rw [hμDegree, hζDegree] at hdeg
      have hqone : q = 1 := by
        exact_mod_cast hdeg.symm
      exact hqprime.ne_one hqone
    exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hμirr i j0) hζIrr hne
  have hζμ_entry :
      ∀ i : I, Section1.scalarProduct M ζ (μ i j0) = 0 := by
    intro i
    simpa [Section1.scalarProduct_star_swap] using congrArg star (hμζ_entry i)
  have hentry_col :
      ∀ i : I,
        Section1.scalarProduct M (μ i j0) (Section10.muColumn μ j0) = 1 := by
    intro i
    rw [Section10.muColumn]
    have hsum_fun :
        (∑ k : I, μ k j0) = fun x => ∑ k : I, μ k j0 x := by
      ext x
      simp
    rw [hsum_fun, Section1.scalarProduct_fintype_sum_right]
    rw [Finset.sum_eq_single i]
    · exact Section10.scalarProduct_irreducible_self (hμirr i j0)
    · intro k _hk hk_ne
      have hpair_ne : (i, j0) ≠ (k, j0) := by
        intro hpair
        exact hk_ne ((Prod.ext_iff.mp hpair).1.symm)
      exact
        Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hμirr i j0) (hμirr k j0)
          (hdistinct (i, j0) (k, j0) hpair_ne)
    · intro hi_not
      simp at hi_not
  have hμself :
      Section1.scalarProduct M (Section10.muColumn μ j0) (Section10.muColumn μ j0) =
        (q : ℂ) := by
    rw [Section10.muColumn]
    have hsum_fun :
        (∑ i : I, μ i j0) = fun x => ∑ i : I, μ i j0 x := by
      ext x
      simp
    have hentry_col' :
        ∀ i : I,
          Section1.scalarProduct M (μ i j0) (fun x => ∑ k : I, μ k j0 x) = 1 := by
      intro i
      simpa [Section10.muColumn, hsum_fun] using hentry_col i
    rw [hsum_fun, Section1.scalarProduct_fintype_sum_left]
    simp [hentry_col', hcardI]
  have hμζ :
      Section1.scalarProduct M (Section10.muColumn μ j0) ζ = 0 := by
    rw [Section10.muColumn]
    have hsum_fun :
        (∑ i : I, μ i j0) = fun x => ∑ i : I, μ i j0 x := by
      ext x
      simp
    rw [hsum_fun, Section1.scalarProduct_fintype_sum_left]
    simp [hμζ_entry]
  have hζμ :
      Section1.scalarProduct M ζ (Section10.muColumn μ j0) = 0 := by
    rw [Section10.muColumn]
    have hsum_fun :
        (∑ i : I, μ i j0) = fun x => ∑ i : I, μ i j0 x := by
      ext x
      simp
    rw [hsum_fun, Section1.scalarProduct_fintype_sum_right]
    simp [hζμ_entry]
  have hζself : Section1.scalarProduct M ζ ζ = 1 :=
    Section10.scalarProduct_irreducible_self hζIrr
  have hαself : Section1.scalarProduct M α α = (q : ℂ) + 1 := by
    dsimp [α]
    rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
      Section5.scalarProduct_sub_right_pf53, hμself, hμζ, hζμ, hζself]
    ring
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζDegreeW1 : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hsupp :=
    Section10.theorem_10_9_candidate_supportedOn_primeDadeA0_supported
      h11.1 hNotation rfl hζS hζIrr hζDegreeW1
  have hτIso :
      Section4Scratch.tau_isometry_on_primeDadeA0_statement
        (W1.subgroupOf M) (W2.subgroupOf M) W A τ := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, _h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
    exact hTauIso
  have hcolClass : Section1.IsClassFunction (Section10.muColumn μ j0) := by
    intro x g
    rw [Section10.muColumn]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _hi =>
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup
        (hμirr i j0) x g)
  have hζClass : Section1.IsClassFunction ζ :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup hζIrr
  have hαClass : Section1.IsClassFunction α := by
    intro x g
    dsimp [α]
    simp [hcolClass x g, hζClass x g]
  unfold Section5.cfNormSq
  rw [hτIso α α hαClass hαClass hsupp hsupp, hαself]
  simp

/-- The conjugate difference `ζ - ζ̄` is supported on the local `A₀` set from
the Section 10 notation. -/
private theorem theorem_11_9_SHC_sub_conjugate_supportedOn_a0_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.supportedOn (ζ - Section1.conjugateCharacter ζ) A0 := by
  intro h11 hNotation hSHC hζ
  have hζbar :
      Section1.conjugateCharacter ζ ∈ SHC :=
    theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ζ hζ
  have hζDegree :
      Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζbarDegree :
      Section1.degree (Section1.conjugateCharacter ζ) = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ (Section1.conjugateCharacter ζ) p q
      h11 hSHC hζbar
  have hdegzero :
      Section1.degree (ζ - Section1.conjugateCharacter ζ) = 0 := by
    change Section1.degree ζ - Section1.degree (Section1.conjugateCharacter ζ) = 0
    rw [hζDegree, hζbarDegree]
    ring
  have h46 :=
    Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
      h11.1 hNotation
  rcases hNotation with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
      _hW, hA0, _h46Selected, _hω, _hIso, _hVirt, _hPrin, _hσAgreeCyc,
        _h45, _h48, _hTauA0,
        _hFull⟩
  have hA0punct : Section4Scratch.puncturedSet ⊆ A0 := by
    intro x hx
    rw [hA0]
    exact Section4Scratch.puncturedSet_subset_a0Set_of_hypothesis_4_6_self h46 hx
  exact Section10.supportedOn_of_degree_eq_zero_of_punctured_subset hA0punct hdegzero

/-- The source scalar-product nonvanishing used in PF `(11.9)(a)`:
`((μ₀ - ζ)^τ, (ζ - ζ̄)^τ) ≠ 0`. -/
private theorem theorem_11_9_tau_muColumn_sub_SHC_conjugate_gap_scalarProduct_ne_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                (τ (ζ - Section1.conjugateCharacter ζ)) ≠
              0 := by
  intro h11 hNotation hSHC hζ
  classical
  let α : Section1.ClassFunction M := Section10.muColumn μ j0 - ζ
  let β : Section1.ClassFunction M := ζ - Section1.conjugateCharacter ζ
  have hsuppαA0 : Section1.supportedOn α A0 := by
    dsimp [α]
    exact theorem_11_9_muColumn_sub_SHC_supportedOn_a0_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hsuppβA0 : Section1.supportedOn β A0 := by
    dsimp [β]
    exact theorem_11_9_SHC_sub_conjugate_supportedOn_a0_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hA0eq :
      A0 = Section4Scratch.a0Set (W2.subgroupOf M) W A := by
    rcases hNotation with
      ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource,
        _hW, hA0, _h46, _hω, _hIso, _hVirt, _hPrin, _hσAgreeCyc, _h45, _h48, _hTauA0,
          _hFull⟩
    exact hA0
  have hsuppα :
      Section1.supportedOn α (Section4Scratch.a0Set (W2.subgroupOf M) W A) := by
    simpa [hA0eq] using hsuppαA0
  have hsuppβ :
      Section1.supportedOn β (Section4Scratch.a0Set (W2.subgroupOf M) W A) := by
    simpa [hA0eq] using hsuppβA0
  have hτIso :
      Section4Scratch.tau_isometry_on_primeDadeA0_statement
        (W1.subgroupOf M) (W2.subgroupOf M) W A τ := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
      ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
    rcases hFull with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
        hFullRest⟩
    rcases hFullRest with
      ⟨_hω, _h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
    exact hTauIso
  have hcolClass : Section1.IsClassFunction (Section10.muColumn μ j0) := by
    intro x g
    rw [Section10.muColumn]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _hi =>
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup
        (Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData
          hNotation i j0) x g)
  have hζClass : Section1.IsClassFunction ζ :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup
      (theorem_11_9_SHC_irreducible_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ)
  have hζbarClass :
      Section1.IsClassFunction (Section1.conjugateCharacter ζ) := by
    intro x g
    simpa [Section1.conjugateCharacter] using congrArg star (hζClass x g)
  have hαClass : Section1.IsClassFunction α := by
    intro x g
    dsimp [α]
    simp [hcolClass x g, hζClass x g]
  have hβClass : Section1.IsClassFunction β := by
    intro x g
    dsimp [β]
    simp [hζClass x g, hζbarClass x g]
  have hζbarSHC : Section1.conjugateCharacter ζ ∈ SHC :=
    theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ζ hζ
  have hζS : ζ ∈ S := ((hSHC.2 ζ).mp hζ).1
  have hζbarS : Section1.conjugateCharacter ζ ∈ S :=
    ((hSHC.2 (Section1.conjugateCharacter ζ)).mp hζbarSHC).1
  have hζIrrExact : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hζbarDegree :
      Section1.degree (Section1.conjugateCharacter ζ) = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ (Section1.conjugateCharacter ζ) p q
      h11 hSHC hζbarSHC
  have hsuppαExact :=
    Section10.theorem_10_9_candidate_supportedOn_primeDadeA0_supported
      h11.1 hNotation rfl hζS hζIrrExact hζDegree
  have hsuppβExact :
      Section1.supportedOn β
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    have hζDerived :=
      Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
        h11.1 hζS
    have hζbarDerived :=
      Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
        h11.1 hζbarS
    have hβDegree : Section1.degree β = 0 := by
      change Section1.degree ζ -
        Section1.degree (Section1.conjugateCharacter ζ) = 0
      rw [hζDegree, hζbarDegree]
      ring
    exact
      Section10.supportedOn_primeDadeA0_of_supportedOn_derivedSubgroup_degree_zero
        hNotation
          (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
            h11.1 hNotation)
          hβClass (Section5.supportedOn_sub hζDerived hζbarDerived)
          hβDegree
  have hτsp :
      Section1.scalarProduct G (τ α) (τ β) =
        Section1.scalarProduct M α β :=
    hτIso α β hαClass hβClass hsuppαExact hsuppβExact
  have hζbar :
      Section1.conjugateCharacter ζ ∈ SHC :=
    theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ζ hζ
  have hμζ :
      Section1.scalarProduct M (Section10.muColumn μ j0) ζ = 0 :=
    theorem_11_8_muColumn_SHC_scalarProduct_eq_zero_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hμζbar :
      Section1.scalarProduct M (Section10.muColumn μ j0)
          (Section1.conjugateCharacter ζ) =
        0 :=
    theorem_11_8_muColumn_SHC_scalarProduct_eq_zero_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ
      (Section1.conjugateCharacter ζ) p q h11 hNotation hSHC hζbar
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζbarIrr :
      Section1.IsIrreducibleCharacterOnGroup (Section1.conjugateCharacter ζ) :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ
      (Section1.conjugateCharacter ζ) p q h11 hNotation hSHC hζbar
  have hζne : ζ ≠ Section1.conjugateCharacter ζ := by
    have hζS : ζ ∈ S :=
      theorem_11_8_SHC_subset_S hSHC hζ
    rcases h11 with ⟨h10, _hrest⟩
    exact (Section10.hypothesis_5_2_a_of_hypothesis_10_1_supported_data h10 ⟨ζ, hζS⟩).2
  have hζself : Section1.scalarProduct M ζ ζ = 1 :=
    Section10.scalarProduct_irreducible_self hζIrr
  have hζζbar :
      Section1.scalarProduct M ζ (Section1.conjugateCharacter ζ) = 0 :=
    Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hζIrr hζbarIrr hζne
  have hlocal : Section1.scalarProduct M α β = -1 := by
    dsimp [α, β]
    rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
      Section5.scalarProduct_sub_right_pf53, hμζ, hμζbar, hζself, hζζbar]
    ring
  change Section1.scalarProduct G (τ α) (τ β) ≠ 0
  rw [hτsp, hlocal]
  norm_num

/-- If a projection is orthogonal to a test vector but the original vector has
nonzero scalar product with that test vector, the projection residual is
nonzero. -/
private theorem theorem_11_9_projection_residual_ne_of_scalarProduct_ne
    {G : Type u}
    [Group G]
    [Finite G]
    (ψ projection θ : Section1.ClassFunction G) :
    Section1.scalarProduct G ψ θ ≠ 0 →
      Section1.scalarProduct G projection θ = 0 →
        ψ - projection ≠ 0 := by
  intro hψθ hprojection hresidual
  have hψ_eq : ψ = projection := sub_eq_zero.mp hresidual
  apply hψθ
  rw [hψ_eq]
  exact hprojection

/-- PF `(5.3.b)` makes the coherent-extension image of `ζ - ζ̄` orthogonal to
every Section 10 transformed irreducible. The agreement condition in the
coherent extension then transports this to the original Dade map `τ`. -/
private theorem theorem_11_9_tau_SHC_sub_conjugate_sigma_omega_scalarProduct_eq_zero_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            ∀ i j,
              Section1.scalarProduct G
                (τ (ζ - Section1.conjugateCharacter ζ)) (σ (ω i j)) = 0 := by
  intro h11 hNotation hSHC hζ i j
  classical
  let : Fintype M := Fintype.ofFinite M
  let ζbar : Section1.ClassFunction M := Section1.conjugateCharacter ζ
  have hζbar : ζbar ∈ SHC := by
    dsimp [ζbar]
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC ζ hζ
  have hζbarbar_eq : Section1.conjugateCharacter ζbar = ζ := by
    ext x
    simp [ζbar, Section1.conjugateCharacter]
  have hζbarbar : Section1.conjugateCharacter ζbar ∈ SHC := by
    simpa [hζbarbar_eq] using hζ
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζbarIrr : Section1.IsIrreducibleCharacterOnGroup ζbar :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζbar p q
      h11 hNotation hSHC hζbar
  rcases theorem_11_8_exists_initial_source_packages_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ p q
      h11 hNotation hSHC with
    ⟨_d, _n, _δ, _hUniform, _u, _hu, _S1τ, τ₁, _hTrans, hExt⟩
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with
    ⟨σM, xChar, H_A, H_A0, hFull⟩
  have hsub : SHC ⊆ S := theorem_11_8_SHC_subset_S hSHC
  have hclosed : ∀ χ : Section1.ClassFunction M, χ ∈ SHC →
      Section1.conjugateCharacter χ ∈ SHC := by
    intro χ hχ
    exact theorem_11_5_subfamily_conjugate_closed_of_hypothesis
      M MF H U C H0 W1 W2 (H ⊔ C) S SHC τ p q h11 hSHC χ hχ
  have h10 :
      Section10.hypothesis_10_1_supported_data M MF W1 W2 (section16HatW W1 W2) S τ :=
    h11.1
  have h52a : Section5.hypothesis_5_2_a_statement SHC :=
    Section5.hypothesis_5_2_a_subset hsub hclosed
      (Section10.hypothesis_5_2_a_of_hypothesis_10_1_supported_data h10)
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) SHC := by
    intro χ hχ
    exact Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data h10 χ (hsub hχ)
  have hRpack :=
    Section5.theorem_5_3_b_core
      (K := derivedSubgroup M)
      (W1 := W1.subgroupOf M)
      (W2 := W2.subgroupOf M)
      (W := W)
      (H := derivedSubgroup M)
      (A := A)
      (i0 := i0)
      (j0 := j0)
      (ω := ω)
      (σL := σM)
      (σ := σ)
      (piChar := μ)
      (xChar := xChar)
      (deltaSign := fun j => (δSign j : ℂ))
      (τ := τ)
      (S := SHC)
      (Section5.theorem_5_3_b_core_context_of_supported_pf53 M hFull)
      ⟨ζ, hζ⟩
      h52a
      hInd
  rcases hRpack with ⟨R53, hsetup, h52a53, h52b, h52c, h52d, h52e, hExtra⟩
  let X : SHC := ⟨ζ, hζ⟩
  let Xbar : SHC := ⟨ζbar, hζbar⟩
  have hpairSubsetX :
      ({(X : Section1.ClassFunction M),
        Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
        Finset (Section1.ClassFunction M)) ⊆ SHC := by
    intro χ hχ
    simp at hχ
    rcases hχ with rfl | rfl
    · exact hζ
    · exact hζbar
  have hpairSubsetXbar :
      ({(Xbar : Section1.ClassFunction M),
        Section1.conjugateCharacter (Xbar : Section1.ClassFunction M)} :
        Finset (Section1.ClassFunction M)) ⊆ SHC := by
    intro χ hχ
    simp [Xbar, ζbar, hζbarbar_eq] at hχ
    rcases hχ with rfl | rfl
    · exact hζbar
    · exact hζ
  have hpairIsoX :
      Section5.isCFLinearIsometryOnSpan
        ({(X : Section1.ClassFunction M),
          Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
          Finset (Section1.ClassFunction M)) τ₁ :=
    Section5.isCFLinearIsometryOnSpan_mono hpairSubsetX hExt.1
  have hpairVirtX :
      Section5.mapsIntegerSpanToVirtualCharacters
        ({(X : Section1.ClassFunction M),
          Section1.conjugateCharacter (X : Section1.ClassFunction M)} :
          Finset (Section1.ClassFunction M)) τ₁ :=
    Section5.mapsIntegerSpanToVirtualCharacters_mono hpairSubsetX hExt.2.1
  have hpairIsoXbar :
      Section5.isCFLinearIsometryOnSpan
        ({(Xbar : Section1.ClassFunction M),
          Section1.conjugateCharacter (Xbar : Section1.ClassFunction M)} :
          Finset (Section1.ClassFunction M)) τ₁ :=
    Section5.isCFLinearIsometryOnSpan_mono hpairSubsetXbar hExt.1
  have hpairVirtXbar :
      Section5.mapsIntegerSpanToVirtualCharacters
        ({(Xbar : Section1.ClassFunction M),
          Section1.conjugateCharacter (Xbar : Section1.ClassFunction M)} :
          Finset (Section1.ClassFunction M)) τ₁ :=
    Section5.mapsIntegerSpanToVirtualCharacters_mono hpairSubsetXbar hExt.2.1
  have hdiffOnX :
      Section5.integerSpanOn SHC Section5.puncturedSet
        ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) := by
    dsimp [X]
    refine ⟨Section5.integerSpan_sub (Section5.integerSpan_of_mem SHC hζ)
      (Section5.integerSpan_of_mem SHC hζbar), ?_⟩
    apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
    change Section1.degree ζ - Section1.degree (Section1.conjugateCharacter ζ) = 0
    rw [Section5.degree_conjugateCharacter_eq_of_isCharacter (hsetup.2 X)]
    ring
  have hdiffOnXbar :
      Section5.integerSpanOn SHC Section5.puncturedSet
        ((Xbar : Section1.ClassFunction M) -
          Section1.conjugateCharacter (Xbar : Section1.ClassFunction M)) := by
    dsimp [Xbar]
    refine ⟨Section5.integerSpan_sub (Section5.integerSpan_of_mem SHC hζbar)
      (Section5.integerSpan_of_mem SHC hζbarbar), ?_⟩
    apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
    change Section1.degree ζbar - Section1.degree (Section1.conjugateCharacter ζbar) = 0
    rw [Section5.degree_conjugateCharacter_eq_of_isCharacter (hsetup.2 Xbar)]
    ring
  have hagreeX :
      τ₁ ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) =
        τ ((X : Section1.ClassFunction M) -
          Section1.conjugateCharacter (X : Section1.ClassFunction M)) :=
    hExt.2.2 _ hdiffOnX
  have hagreeXbar :
      τ₁ ((Xbar : Section1.ClassFunction M) -
          Section1.conjugateCharacter (Xbar : Section1.ClassFunction M)) =
        τ ((Xbar : Section1.ClassFunction M) -
          Section1.conjugateCharacter (Xbar : Section1.ClassFunction M)) :=
    hExt.2.2 _ hdiffOnXbar
  have hsubsetX : Section5.isSubsetSumOf (R53 X) (τ₁ (X : Section1.ClassFunction M)) :=
    Section5.theorem_5_5 SHC τ R53 hsetup h52a53 h52b h52c h52d h52e
      X τ₁ hpairIsoX hpairVirtX hagreeX
  have hsubsetXbar :
      Section5.isSubsetSumOf (R53 Xbar) (τ₁ (Xbar : Section1.ClassFunction M)) :=
    Section5.theorem_5_5 SHC τ R53 hsetup h52a53 h52b h52c h52d h52e
      Xbar τ₁ hpairIsoXbar hpairVirtXbar hagreeXbar
  have homega :
      σ (ω i j) ∈
        (Finset.univ.image fun p : I × J => σ (ω p.1 p.2)) := by
    exact Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩
  have hζ_orth :
      Section1.scalarProduct G (τ₁ ζ) (σ (ω i j)) = 0 := by
    simpa [X] using
      Section10.scalarProduct_subsetSum_left_eq_zero_of_orthogonalFinsets
        hsubsetX (hExtra X hζIrr) homega
  have hζbar_orth :
      Section1.scalarProduct G (τ₁ ζbar) (σ (ω i j)) = 0 := by
    simpa [Xbar] using
      Section10.scalarProduct_subsetSum_left_eq_zero_of_orthogonalFinsets
        hsubsetXbar (hExtra Xbar hζbarIrr) homega
  have hτeq : τ₁ (ζ - ζbar) = τ (ζ - ζbar) := by
    simpa [X, ζbar] using hagreeX
  rw [← hτeq, map_sub, Section5.scalarProduct_sub_left_pf53, hζ_orth, hζbar_orth]
  ring

/-- The finite projection onto the Section 10 transformed irreducibles is
orthogonal to `τ (ζ - ζ̄)`. -/
private theorem theorem_11_9_tau_projection_orthogonal_SHC_conjugate_gap_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            let ψ : Section1.ClassFunction G :=
              τ (Section10.muColumn μ j0 - ζ)
            let a : I → J → ℂ :=
              fun i j => Section1.scalarProduct G ψ (σ (ω i j))
            let projection : Section1.ClassFunction G :=
              Section1.weightedFamilySum
                (fun x : I × J => a x.1 x.2)
                (fun x : I × J => σ (ω x.1 x.2))
            Section1.scalarProduct G projection
              (τ (ζ - Section1.conjugateCharacter ζ)) = 0 := by
  intro h11 hNotation hSHC hζ
  classical
  let ψ : Section1.ClassFunction G :=
    τ (Section10.muColumn μ j0 - ζ)
  let a : I → J → ℂ :=
    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
  let projection : Section1.ClassFunction G :=
    Section1.weightedFamilySum
      (fun x : I × J => a x.1 x.2)
      (fun x : I × J => σ (ω x.1 x.2))
  have hleft :
      Section1.scalarProduct G (τ (ζ - Section1.conjugateCharacter ζ)) projection = 0 := by
    have hzero : ∀ x : I × J,
        Section1.scalarProduct G (τ (ζ - Section1.conjugateCharacter ζ))
          (σ (ω x.1 x.2)) = 0 := by
      intro x
      exact theorem_11_9_tau_SHC_sub_conjugate_sigma_omega_scalarProduct_eq_zero_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ x.1 x.2
    dsimp [projection]
    rw [Section1.scalarProduct_weightedFamilySum_right]
    refine Finset.sum_eq_zero ?_
    intro x _hx
    rw [hzero x]
    simp
  simpa [projection, a, ψ, map_sub, Section1.scalarProduct_star_swap] using congrArg star hleft

/-- A `weightedFamilySum` is unchanged when its coefficient function is
pointwise unchanged. -/
private theorem theorem_11_9_weightedFamilySum_congr_weights
    {G ι : Type*}
    [Finite ι]
    (w v : ι → ℂ)
    (Φ : ι → Section1.ClassFunction G)
    (h : ∀ x, w x = v x) :
    Section1.weightedFamilySum w Φ =
      Section1.weightedFamilySum v Φ := by
  ext g
  simp [Section1.weightedFamilySum, h]

/-- The source coefficient of `muColumn j0 - zeta` against a selected table
entry is the indicator of the base column. -/
private theorem theorem_11_9_muColumn_sub_SHC_muEntry_scalarProduct_eq_ite_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (mu : I -> J -> Section1.ClassFunction M)
    (deltaSign : J -> Int)
    (omega : I -> J -> Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[Complex] Section1.ClassFunction G)
    (tau : Section1.ClassFunction M →ₗ[Complex] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (p q : Nat) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q ->
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0
        mu deltaSign omega sigma tau ->
        section11Subfamily (H ⊔ C) S SHC ->
          zeta ∈ SHC ->
            forall i j,
              Section1.scalarProduct M (Section10.muColumn mu j0 - zeta) (mu i j) =
                if j = j0 then 1 else 0 := by
  intro h11 hNotation hSHC hzeta i j
  classical
  have hmuIrr : forall r s, Section1.IsIrreducibleCharacterOnGroup (mu r s) :=
    Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData hNotation
  have hdistinct :
      forall x y : I × J, x ≠ y -> mu x.1 x.2 ≠ mu y.1 y.2 := by
    rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
        hNotation with
      ⟨_sigmaM, _xChar, _H_A, _H_A0, hSupported⟩
    rcases hSupported with
      ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A, hRest⟩
    rcases hRest with
      ⟨_homega, h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
        _hTauIso, _hTauPunct, _hTauVirt, _hPF39⟩
    exact h43b.2.2.2.1
  have hzetaIrr : Section1.IsIrreducibleCharacterOnGroup zeta :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
        zeta p q h11 hNotation hSHC hzeta
  have hqPrime : Nat.Prime q :=
    (theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S tau p q h11).2.1
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    exact hqW1
  have hzetaDegree : Section1.degree zeta = (q : Complex) := by
    rw [theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC tau zeta p q h11 hSHC hzeta, ← hqW1]
  rcases Section10.theorem_10_3_supported M MF W1 W2
      (section16HatW W1 W2) W A A0 S tau i0 j0 mu deltaSign omega sigma
      h11.1 hNotation with
    ⟨d, n, delta, hUniform⟩
  rcases hUniform with
    ⟨_hcardI, _hcardJ, _hprime, _hdgt, hdelta, hnpos, hdegree, _hsign, hdn⟩
  have hd_ne_q : d ≠ q := by
    intro hdq
    have hdn' : (q : Int) = (n : Int) * (q : Int) + delta := by
      simpa [hdq, hqW1] using hdn
    have hnInt : (1 : Int) ≤ (n : Int) := by exact_mod_cast hnpos
    have hqInt : (2 : Int) ≤ (q : Int) := by exact_mod_cast hqPrime.two_le
    rcases hdelta with hdelta | hdelta
    · rw [hdelta] at hdn'
      have hnonneg : 0 ≤ ((n : Int) - 1) * (q : Int) :=
        mul_nonneg (sub_nonneg.mpr hnInt) (by omega)
      nlinarith
    · rw [hdelta] at hdn'
      by_cases hn1 : n = 1
      · subst n
        norm_num at hdn'
      · have hn2Nat : 2 ≤ n := by omega
        have hn2 : (2 : Int) ≤ (n : Int) := by exact_mod_cast hn2Nat
        have hmul : (2 : Int) * (q : Int) ≤ (n : Int) * (q : Int) :=
          mul_le_mul_of_nonneg_right hn2 (by omega)
        nlinarith
  have hmu_ne_zeta : mu i j ≠ zeta := by
    intro heq
    have hdeg := congrArg Section1.degree heq
    by_cases hj : j = j0
    · subst j
      rw [Section10.baseColumn_degree_one_of_section10FourSixNotationSupportedData_pairing
        hNotation i, hzetaDegree] at hdeg
      exact hqPrime.ne_one (by exact_mod_cast hdeg.symm)
    · rw [hdegree i j hj, hzetaDegree] at hdeg
      exact hd_ne_q (by exact_mod_cast hdeg)
  have hcolEntry :
      Section1.scalarProduct M (Section10.muColumn mu j0) (mu i j) =
        if j = j0 then 1 else 0 := by
    rw [Section10.muColumn]
    have hsum :
        (∑ r : I, mu r j0) = fun x => ∑ r : I, mu r j0 x := by
      ext x
      simp
    rw [hsum, Section1.scalarProduct_fintype_sum_left]
    by_cases hj : j = j0
    · subst j
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · exact Section10.scalarProduct_irreducible_self (hmuIrr i j0)
      · intro r _hr hri
        exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hmuIrr r j0) (hmuIrr i j0)
          (hdistinct (r, j0) (i, j0) (by
            intro heq
            exact hri (congrArg Prod.fst heq)))
      · simp
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro r _hr
      exact Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne (hmuIrr r j0) (hmuIrr i j)
        (hdistinct (r, j0) (i, j) (by
          intro heq
          exact hj (congrArg Prod.snd heq).symm))
  have hzetaEntry : Section1.scalarProduct M zeta (mu i j) = 0 :=
    Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hzetaIrr (hmuIrr i j) hmu_ne_zeta.symm
  rw [Section5.scalarProduct_sub_left_pf53, hcolEntry, hzetaEntry]
  simp


private theorem theorem_11_9_galois_inducedCF
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) [Finite H]
    (gamma : Gal(ℂ/ℚ))
    (theta : Section1.ClassFunction H) :
    Section3.classFunctionGaloisConjugate gamma (Section1.inducedCF H theta) =
      Section1.inducedCF H
        (Section3.classFunctionGaloisConjugate gamma theta) := by
  classical
  funext g
  unfold Section3.classFunctionGaloisConjugate Section1.inducedCF
    Section1.inducedClassFunction
  rw [map_mul, map_inv₀, map_sum]
  simp only [map_natCast]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _hx
  by_cases hmem : x * g * x⁻¹ ∈ H
  · simp [hmem]
  · simp [hmem]

private theorem theorem_11_9_galois_subgroupInKernel
    {G : Type u} [Group G]
    (gamma : Gal(ℂ/ℚ))
    (alpha : Section1.ClassFunction G)
    (A : Subgroup G)
    (hker : Section1.subgroupInKernel' alpha A) :
    Section1.subgroupInKernel'
      (Section3.classFunctionGaloisConjugate gamma alpha) A := by
  intro a
  exact congrArg gamma (hker a)

private theorem theorem_11_9_galois_CFOn
    {G : Type u} [Group G]
    (L : Subgroup G) (A : Set G)
    (gamma : Gal(ℂ/ℚ))
    (alpha : Section1.ClassFunction L)
    (hCF : Section2.CFOn L A alpha) :
    Section2.CFOn L A
      (Section3.classFunctionGaloisConjugate gamma alpha) := by
  constructor
  · intro x g
    exact congrArg gamma (hCF.1 x g)
  · intro l hl
    simp [Section3.classFunctionGaloisConjugate, hCF.2 l hl]

private theorem theorem_11_9_scalarProduct_galoisConjugate_eq_of_virtual
    {G : Type u} [Group G] [Finite G]
    (gamma : Gal(ℂ/ℚ))
    (hgamma : Section3.cyclotomicGaloisAction (Nat.card G) gamma)
    (alpha beta : Section1.ClassFunction G)
    (halpha : Theory.Character.IsVirtualCharacter alpha)
    (hbeta : Theory.Character.IsVirtualCharacter beta) :
    Section1.scalarProduct G
        (Section3.classFunctionGaloisConjugate gamma alpha)
        (Section3.classFunctionGaloisConjugate gamma beta) =
      Section1.scalarProduct G alpha beta := by
  rcases hgamma with ⟨e, he, hroot⟩
  have halphaEq :
      Section3.classFunctionGaloisConjugate gamma alpha =
        fun g : G => alpha (g ^ e) := by
    ext g
    exact Section5.virtualCharacter_apply_galois_eq_argumentPow_aux_pf59
      hroot halpha dvd_rfl g
  have hbetaEq :
      Section3.classFunctionGaloisConjugate gamma beta =
        fun g : G => beta (g ^ e) := by
    ext g
    exact Section5.virtualCharacter_apply_galois_eq_argumentPow_aux_pf59
      hroot hbeta dvd_rfl g
  rw [halphaEq, hbetaEq]
  exact Section5.scalarProduct_argumentPow_eq_of_coprime_natCard_pf59 he

private theorem theorem_11_9_muColumn_galois_fixed_of_supported
    {G : Type u} [Group G] [Finite G]
    {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {M W1 W2 : Subgroup G}
    {W : Subgroup M}
    {A A0 : Set M}
    {i0 : I} {j0 : J}
    {mu : I → J → Section1.ClassFunction M}
    {deltaSign : J → ℤ}
    {omega : I → J → Section1.ClassFunction W}
    {sigma : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {tau : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 mu deltaSign omega sigma tau)
    (gamma : Gal(ℂ/ℚ)) :
    Section3.classFunctionGaloisConjugate gamma (Section10.muColumn mu j0) =
      Section10.muColumn mu j0 := by
  classical
  rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
      hNotation with
    ⟨sigmaM, xChar, _H_A, _H_A0, hSupported⟩
  rcases hSupported with
    ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A, hRest⟩
  rcases hRest with
    ⟨homega, h43b, _h43c, _h43d, h45a, _h45b, _hTauCyc, _hTauA0,
      _hTauIso, _hTauPunct, _hTauVirt, _hPF39⟩
  have hbase :=
    Section4.proposition_4_4_base
      (W1.subgroupOf M) (W2.subgroupOf M) W I J i0 j0 omega sigmaM mu
        (fun j => (deltaSign j : ℂ)) homega h43b
  have hxCharBase :
      xChar j0 = Section1.principalCharacter (derivedSubgroup M) := by
    calc
      xChar j0 =
          Section1.subgroupRestriction (derivedSubgroup M) (mu i0 j0) :=
        (h45a.1 i0 j0).symm
      _ = Section1.subgroupRestriction (derivedSubgroup M)
          (Section1.principalCharacter M) := by rw [hbase.2]
      _ = Section1.principalCharacter (derivedSubgroup M) := by
        ext x
        simp [Section1.subgroupRestriction, Section1.principalCharacter]
  have hcol :
      Section10.muColumn mu j0 =
        Section1.inducedCF (derivedSubgroup M) (xChar j0) := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using
      (h45a.2.2 j0).symm
  calc
    Section3.classFunctionGaloisConjugate gamma (Section10.muColumn mu j0) =
        Section3.classFunctionGaloisConjugate gamma
          (Section1.inducedCF (derivedSubgroup M) (xChar j0)) := by rw [hcol]
    _ = Section1.inducedCF (derivedSubgroup M)
          (Section3.classFunctionGaloisConjugate gamma (xChar j0)) :=
      theorem_11_9_galois_inducedCF (derivedSubgroup M) gamma (xChar j0)
    _ = Section1.inducedCF (derivedSubgroup M) (xChar j0) := by
      congr 1
      rw [hxCharBase]
      ext x
      simp [Section3.classFunctionGaloisConjugate,
        Section1.principalCharacter]
    _ = Section10.muColumn mu j0 := hcol.symm

private theorem theorem_11_9_SHC_galoisConjugate_mem_of_hypothesis
    {G : Type u} [Group G] [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SHC : Finset (Section1.ClassFunction M))
    (tau : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (p q : ℕ)
    (gamma : Gal(ℂ/ℚ))
    (hgamma : Section3.cyclotomicGaloisAction (Nat.card G) gamma)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hzeta : zeta ∈ SHC) :
    Section3.classFunctionGaloisConjugate gamma zeta ∈ SHC := by
  classical
  rcases h11.1 with
    ⟨_hM, _hType, hS, _hW1M, _hW2M, _hW12M, _hDade, _h46base,
      _hNotation10, _h52⟩
  have hzetaS : zeta ∈ S := ((hSHC.2 zeta).mp hzeta).1
  have hzetaKer :
      Section1.subgroupInKernel' zeta ((H ⊔ C).subgroupOf M) :=
    ((hSHC.2 zeta).mp hzeta).2
  rcases (hS zeta).mp hzetaS with
    ⟨theta, hthetaIrr, hthetaNe, hzetaEq⟩
  have hgammaM :
      Section3.cyclotomicGaloisAction (Nat.card M) gamma :=
    Section3.cyclotomicGaloisAction_subgroup_pf39 M hgamma
  have hgammaDerived :
      Section3.cyclotomicGaloisAction (Nat.card (derivedSubgroup M)) gamma :=
    Section3.cyclotomicGaloisAction_subgroup_pf39 (derivedSubgroup M) hgammaM
  have hthetaGammaIrr :
      Section1.IsIrreducibleCharacterOnGroup
        (Section3.classFunctionGaloisConjugate gamma theta) :=
    Section3.irreducibleCharacterOnGroup_galoisConjugate_of_cyclotomicAction_pf39
      gamma hthetaIrr hgammaDerived
  have hthetaGammaNe :
      Section3.classFunctionGaloisConjugate gamma theta ≠
        Section1.principalCharacter (derivedSubgroup M) := by
    intro hEq
    apply hthetaNe
    ext x
    apply gamma.injective
    simpa [Section3.classFunctionGaloisConjugate,
      Section1.principalCharacter] using congrFun hEq x
  have hgammaZetaS :
      Section3.classFunctionGaloisConjugate gamma zeta ∈ S := by
    apply (hS _).mpr
    refine ⟨Section3.classFunctionGaloisConjugate gamma theta,
      hthetaGammaIrr, hthetaGammaNe, ?_⟩
    calc
      Section3.classFunctionGaloisConjugate gamma zeta =
          Section3.classFunctionGaloisConjugate gamma
            (Section1.inducedCF (derivedSubgroup M) theta) := by rw [hzetaEq]
      _ = Section1.inducedCF (derivedSubgroup M)
          (Section3.classFunctionGaloisConjugate gamma theta) :=
        theorem_11_9_galois_inducedCF (derivedSubgroup M) gamma theta
  have hgammaZetaKer :
      Section1.subgroupInKernel'
        (Section3.classFunctionGaloisConjugate gamma zeta)
        ((H ⊔ C).subgroupOf M) :=
    theorem_11_9_galois_subgroupInKernel gamma zeta
      ((H ⊔ C).subgroupOf M) hzetaKer
  exact (hSHC.2 _).mpr ⟨hgammaZetaS, hgammaZetaKer⟩

private theorem theorem_11_9_galois_tau_baseColumn_sub_SHC_of_supported
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    {I : Type v} {J : Type w} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {M MF W1 W2 : Subgroup G}
    {V : Set G}
    {W : Subgroup M}
    {A A0 : Set M}
    {S : Finset (Section1.ClassFunction M)}
    {tau : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G}
    {zeta : Section1.ClassFunction M}
    {i0 : I} {j0 : J}
    {mu : I → J → Section1.ClassFunction M}
    {deltaSign : J → ℤ}
    {omega : I → J → Section1.ClassFunction W}
    {sigma : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    {d n : ℕ} {delta : ℤ}
    (h10 : Section10.hypothesis_10_1_supported_data M MF W1 W2 V S tau)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 mu deltaSign omega sigma tau)
    (hzetaS : zeta ∈ S)
    (hzetaIrr : Section1.IsIrreducibleCharacterOnGroup zeta)
    (hzetaDegree : Section1.degree zeta = (Nat.card W1 : ℂ))
    (hUniform : Section10.uniformMuData W1 W2 j0 mu deltaSign d n delta)
    (gamma : Gal(ℂ/ℚ)) :
    Section3.classFunctionGaloisConjugate gamma
        (tau (Section10.muColumn mu j0 - zeta)) =
      tau (Section10.muColumn mu j0 - zeta) +
        tau (zeta - Section3.classFunctionGaloisConjugate gamma zeta) := by
  classical
  have hNotationCopy := hNotation
  rcases hNotationCopy with
    ⟨_MFsrc, _Ms, _Abook, A0book, _A1book, hSource,
      _hW, _hA0, _h46, _homega, _hIso, _hVirt, _hPrin, _hAgree,
      _h45, _h48, _hTauA0, _hFull⟩
  rcases hSource.2.2.2 with ⟨H_A0, hA0M, hTauDade⟩
  have h104a :
      Section10.hypothesis_10_4_a_supported_data
        M MF W1 W2 V W A A0 S tau zeta i0 j0 mu deltaSign omega sigma d n delta :=
    ⟨h10, hNotation, hzetaS, hzetaIrr, hzetaDegree, hUniform⟩
  have hphiCF :
      Section2.CFOn M A0book (Section10.muColumn mu j0 - zeta) :=
    Section10.theorem_10_8_baseColumnMinusXi_CFOn_A0book_of_supported
      h104a hSource
  have hgammaPhiCF :
      Section2.CFOn M A0book
        (Section3.classFunctionGaloisConjugate gamma
          (Section10.muColumn mu j0 - zeta)) :=
    theorem_11_9_galois_CFOn M A0book gamma
      (Section10.muColumn mu j0 - zeta) hphiCF
  have hcolFixed :=
    theorem_11_9_muColumn_galois_fixed_of_supported hNotation gamma
  have hgammaPhiEq :
      Section3.classFunctionGaloisConjugate gamma
          (Section10.muColumn mu j0 - zeta) =
        Section10.muColumn mu j0 -
          Section3.classFunctionGaloisConjugate gamma zeta := by
    ext x
    change gamma (Section10.muColumn mu j0 x - zeta x) =
      Section10.muColumn mu j0 x - gamma (zeta x)
    rw [map_sub]
    have hcolx := congrArg (fun f : Section1.ClassFunction M => f x) hcolFixed
    change gamma (Section10.muColumn mu j0 x) = Section10.muColumn mu j0 x at hcolx
    rw [hcolx]
  calc
    Section3.classFunctionGaloisConjugate gamma
        (tau (Section10.muColumn mu j0 - zeta)) =
        Section3.classFunctionGaloisConjugate gamma
          (Section2.dadeTransform H_A0 hA0M.subset_L
            (Section10.muColumn mu j0 - zeta)) := by
      rw [hTauDade (Section10.muColumn mu j0 - zeta) hphiCF]
    _ = Section2.dadeTransform H_A0 hA0M.subset_L
          (Section3.classFunctionGaloisConjugate gamma
            (Section10.muColumn mu j0 - zeta)) :=
      Section5.galois_dadeTransform_pf59 H_A0 hA0M.subset_L gamma
        (Section10.muColumn mu j0 - zeta)
    _ = tau (Section3.classFunctionGaloisConjugate gamma
          (Section10.muColumn mu j0 - zeta)) :=
      (hTauDade _ hgammaPhiCF).symm
    _ = tau (Section10.muColumn mu j0 -
          Section3.classFunctionGaloisConjugate gamma zeta) := by rw [hgammaPhiEq]
    _ = tau (Section10.muColumn mu j0 - zeta) +
          tau (zeta - Section3.classFunctionGaloisConjugate gamma zeta) := by
      simp only [map_sub]
      abel

private theorem theorem_11_9_galois_correction_orthogonal_of_hypothesis
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I) (j0 : J)
    (mu : I → J → Section1.ClassFunction M)
    (deltaSign : J → ℤ)
    (omega : I → J → Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (tau : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (p q : ℕ)
    (gamma : Gal(ℂ/ℚ))
    (hgamma : Section3.cyclotomicGaloisAction (Nat.card G) gamma)
    (h11 : hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q)
    (hNotation :
      Section10.section10FourSixNotationSupportedData
        M W1 W2 W A A0 i0 j0 mu deltaSign omega sigma tau)
    (hSHC : section11Subfamily (H ⊔ C) S SHC)
    (hzeta : zeta ∈ SHC)
    (i : I) (j : J) :
    Section1.scalarProduct G
        (tau (zeta - Section3.classFunctionGaloisConjugate gamma zeta))
        (sigma (omega i j)) = 0 := by
  classical
  have hgammaZeta :
      Section3.classFunctionGaloisConjugate gamma zeta ∈ SHC :=
    theorem_11_9_SHC_galoisConjugate_mem_of_hypothesis
      M MF H U C H0 W1 W2 S SHC tau zeta p q gamma hgamma h11 hSHC hzeta
  have hzetaDegree : Section1.degree zeta = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC tau zeta p q h11 hSHC hzeta
  have hgammaDegree :
      Section1.degree (Section3.classFunctionGaloisConjugate gamma zeta) =
        Section1.degree zeta := by
    change gamma (Section1.degree zeta) = Section1.degree zeta
    rw [hzetaDegree]
    simp
  rcases theorem_11_8_exists_initial_source_packages_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
        p q h11 hNotation hSHC with
    ⟨_d, _n, _delta, _hUniform, _u, _hu, _S1tau, tau1, _hTrans, hExt⟩
  have hAgree :
      tau1 (zeta - Section3.classFunctionGaloisConjugate gamma zeta) =
        tau (zeta - Section3.classFunctionGaloisConjugate gamma zeta) :=
    Section10.coherentExtension_agreesOn_sub_of_mem_of_degree_eq
      hExt hzeta hgammaZeta hgammaDegree.symm
  have hzetaOrth :
      Section1.scalarProduct G (tau1 zeta) (sigma (omega i j)) = 0 :=
    theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma
        tau tau1 zeta p q h11 hNotation hSHC hzeta hExt i j
  have hgammaZetaOrth :
      Section1.scalarProduct G
        (tau1 (Section3.classFunctionGaloisConjugate gamma zeta))
        (sigma (omega i j)) = 0 :=
    theorem_11_8_coherent_image_sigma_omega_orthogonal_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma
        tau tau1 (Section3.classFunctionGaloisConjugate gamma zeta) p q
          h11 hNotation hSHC hgammaZeta hExt i j
  rw [← hAgree, map_sub, Section5.scalarProduct_sub_left_pf53,
    hzetaOrth, hgammaZetaOrth, sub_self]

set_option maxHeartbeats 800000 in
/-- Constancy of the PF `(11.9)(a)` coefficients along the non-base part of
the base column. -/
private theorem theorem_11_9_tau_axis_fixed_column_coefficient_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 i1 : I)
    (j0 : J)
    (mu : I -> J -> Section1.ClassFunction M)
    (deltaSign : J -> Int)
    (omega : I -> J -> Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[Complex] Section1.ClassFunction G)
    (tau : Section1.ClassFunction M →ₗ[Complex] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (p q : Nat) :
    i1 ≠ i0 ->
      hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q ->
        Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0
          mu deltaSign omega sigma tau ->
          section11Subfamily (H ⊔ C) S SHC ->
            zeta ∈ SHC ->
              forall i, i ≠ i0 ->
                Section1.scalarProduct G
                    (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i j0)) =
                  Section1.scalarProduct G
                    (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i1 j0)) := by
  intro hi1 h11 hNotation hSHC hzeta i hi
  classical
  have hNotationCopy := hNotation
  rcases hNotationCopy with
    ⟨_MF, _Ms, _Abook, _A0book, _A1book, _hSource, _hW, _hA0,
      _h46outer, _h33, _hIsoOuter, _hVirtOuter, _hPrinOuter, hAgreeOuter,
      _h45outer, _h48outer, _hTauA0outer, _hFullOuter⟩
  rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData
      hNotation with
    ⟨_sigmaM, _xChar, _H_A, _H_A0, hSupported⟩
  rcases hSupported with
    ⟨h46, _hW2K, h31Image, hIso, hVirt, _hClass, _hPrin, _h22A, hRest⟩
  rcases hRest with
    ⟨homega, _h43b, _h43c, _h43d, _h45a, _h45b, _hTauCyc, _hTauA0,
      _hTauIso, _hTauPunct, _hTauVirt, _hPF39⟩
  have h10Copy := h11.1
  rcases h10Copy with
    ⟨_hM10, _hType10, _hS10, hW1M, _hW2M, _hW12M, _hDade10,
      _h46base10, _hNotation10, _h5210⟩
  have hqPrime : Nat.Prime q :=
    (theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S tau p q h11).2.1
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    exact hqW1
  have hW1prime : Nat.Prime (Nat.card W1) := by
    rw [← hqW1]
    exact hqPrime
  have hW1primeLocal : Nat.Prime (Nat.card (W1.subgroupOf M)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hW1M).toEquiv]
    exact hW1prime
  have h31Local :
      Section3.hypothesis_3_1_statement
        (W1.subgroupOf M) (W2.subgroupOf M) W :=
    Section4Scratch.hypothesis_3_1_of_hypothesis_4_6_pf45 h46
  rcases Section8.baseColumn_galoisConjugate_of_subgroupImage_section3_fields
      h31Local h31Image homega hIso hVirt hAgreeOuter hW1primeLocal hi hi1 with
    ⟨gamma, hgamma, hSigmaGamma⟩
  have hzetaIrr : Section1.IsIrreducibleCharacterOnGroup zeta :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
        zeta p q h11 hNotation hSHC hzeta
  have hzetaS : zeta ∈ S := ((hSHC.2 zeta).mp hzeta).1
  have hzetaDegree : Section1.degree zeta = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC tau zeta p q h11 hSHC hzeta
  rcases Section10.theorem_10_3_supported M MF W1 W2
      (section16HatW W1 W2) W A A0 S tau i0 j0 mu deltaSign omega sigma
      h11.1 hNotation with
    ⟨d, n, delta, hUniform⟩
  have hAutPhi :
      Section3.classFunctionGaloisConjugate gamma
          (tau (Section10.muColumn mu j0 - zeta)) =
        tau (Section10.muColumn mu j0 - zeta) +
          tau (zeta - Section3.classFunctionGaloisConjugate gamma zeta) :=
    theorem_11_9_galois_tau_baseColumn_sub_SHC_of_supported
      h11.1 hNotation hzetaS hzetaIrr hzetaDegree hUniform gamma
  have hCorrectionOrth :
      Section1.scalarProduct G
          (tau (zeta - Section3.classFunctionGaloisConjugate gamma zeta))
          (sigma (omega i j0)) = 0 :=
    theorem_11_9_galois_correction_orthogonal_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
        zeta p q gamma hgamma h11 hNotation hSHC hzeta i j0
  have hPhiVirt :
      Theory.Character.IsVirtualCharacter
        (tau (Section10.muColumn mu j0 - zeta)) :=
    theorem_11_9_tau_muColumn_sub_SHC_virtual_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
        zeta p q h11 hNotation hSHC hzeta
  have hEtaVirt :
      Theory.Character.IsVirtualCharacter (sigma (omega i1 j0)) :=
    theorem_11_9_sigma_omega_virtual_of_section10FourSixNotationData
      hNotation i1 j0
  have hGaloisPair :
      Section1.scalarProduct G
          (Section3.classFunctionGaloisConjugate gamma
            (tau (Section10.muColumn mu j0 - zeta)))
          (Section3.classFunctionGaloisConjugate gamma (sigma (omega i1 j0))) =
        Section1.scalarProduct G
          (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i1 j0)) :=
    theorem_11_9_scalarProduct_galoisConjugate_eq_of_virtual
      gamma hgamma (tau (Section10.muColumn mu j0 - zeta))
        (sigma (omega i1 j0)) hPhiVirt hEtaVirt
  calc
    Section1.scalarProduct G
        (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i j0)) =
        Section1.scalarProduct G
          (Section3.classFunctionGaloisConjugate gamma
            (tau (Section10.muColumn mu j0 - zeta)))
          (sigma (omega i j0)) := by
      symm
      rw [hAutPhi, Section1.scalarProduct_add_left, hCorrectionOrth, add_zero]
    _ = Section1.scalarProduct G
          (Section3.classFunctionGaloisConjugate gamma
            (tau (Section10.muColumn mu j0 - zeta)))
          (Section3.classFunctionGaloisConjugate gamma (sigma (omega i1 j0))) := by
      rw [← hSigmaGamma]
    _ = Section1.scalarProduct G
          (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i1 j0)) :=
      hGaloisPair

/-- Constancy of the PF `(11.9)(a)` coefficients along the non-base part of
the base row. -/
private theorem theorem_11_9_tau_axis_fixed_row_coefficient_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 j1 : J)
    (mu : I -> J -> Section1.ClassFunction M)
    (deltaSign : J -> Int)
    (omega : I -> J -> Section1.ClassFunction W)
    (sigma : Section1.ClassFunction W →ₗ[Complex] Section1.ClassFunction G)
    (tau : Section1.ClassFunction M →ₗ[Complex] Section1.ClassFunction G)
    (zeta : Section1.ClassFunction M)
    (p q : Nat) :
    j1 ≠ j0 ->
      hypothesis_11_2_data M MF H U C H0 W1 W2 S tau p q ->
        Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0
          mu deltaSign omega sigma tau ->
          section11Subfamily (H ⊔ C) S SHC ->
            zeta ∈ SHC ->
              forall j, j ≠ j0 ->
                Section1.scalarProduct G
                    (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i0 j)) =
                  Section1.scalarProduct G
                    (tau (Section10.muColumn mu j0 - zeta)) (sigma (omega i0 j1)) := by
  intro hj1 h11 hNotation hSHC hzeta j hj
  classical
  let phi : Section1.ClassFunction M := Section10.muColumn mu j0 - zeta
  let beta : Section1.ClassFunction M := mu i0 j - mu i0 j1
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with
    ⟨sigmaM, xChar, _H_A, _H_A0, hSupported⟩
  rcases hSupported with
    ⟨_h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A, hRest⟩
  rcases hRest with
    ⟨homega, h43b, h43c, h43d, h45a, _h45b, _hTauCyc, _hTauA0,
      hTauIso, _hTauPunct, _hTauVirt, _hPF39⟩
  have hmuIrr : forall r s, Section1.IsIrreducibleCharacterOnGroup (mu r s) :=
    h43b.2.2.1
  have hzetaIrr : Section1.IsIrreducibleCharacterOnGroup zeta :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
        zeta p q h11 hNotation hSHC hzeta
  have hcolClass : Section1.IsClassFunction (Section10.muColumn mu j0) := by
    intro x g
    rw [Section10.muColumn]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun r _hr =>
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup (hmuIrr r j0) x g)
  have hphiClass : Section1.IsClassFunction phi := by
    intro x g
    dsimp [phi]
    simp [hcolClass x g,
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup hzetaIrr x g]
  have hbetaClass : Section1.IsClassFunction beta := by
    intro x g
    dsimp [beta]
    simp [Section10.isClassFunction_of_isIrreducibleCharacterOnGroup (hmuIrr i0 j) x g,
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup (hmuIrr i0 j1) x g]
  have hzetaS : zeta ∈ S := ((hSHC.2 zeta).mp hzeta).1
  have hzetaDegree : Section1.degree zeta = (Nat.card W1 : Complex) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC tau zeta p q h11 hSHC hzeta
  have hphiSupport :
      Section1.supportedOn phi
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    dsimp [phi]
    exact Section10.theorem_10_9_candidate_supportedOn_primeDadeA0_supported
      h11.1 hNotation rfl hzetaS hzetaIrr hzetaDegree
  rcases Section10.theorem_10_3_supported M MF W1 W2
      (section16HatW W1 W2) W A A0 S tau i0 j0 mu deltaSign omega sigma
      h11.1 hNotation with
    ⟨_d, _n, _delta, hUniform⟩
  have hdegree : Section1.degree (mu i0 j) = Section1.degree (mu i0 j1) :=
    (hUniform.2.2.2.2.2.2.1 i0 j hj).trans
      (hUniform.2.2.2.2.2.2.1 i0 j1 hj1).symm
  have h48 := Section10.theorem_4_8_of_section10FourSixNotationSupportedData hNotation
  rcases h48 i0 j j1 hj hj1 hdegree with
    ⟨_hbetaSupportBroad, _hsignEq, himage⟩
  have h47 :
      Section4Scratch.theorem_4_7_statement
        (derivedSubgroup M) (derivedSubgroup M) A :=
    Section4Scratch.theorem_4_7
      (K := derivedSubgroup M)
      (W1 := W1.subgroupOf M)
      (W2 := W2.subgroupOf M)
      (W := W)
      (H := derivedSubgroup M)
      (A := A)
      _h46
  have hbetaSupport :
      Section1.supportedOn beta
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    dsimp [beta]
    exact Section4Scratch.supportedOn_diff_primeDadeA0_of_equal_degree_pf45
      (derivedSubgroup M) (W1.subgroupOf M) (W2.subgroupOf M) W
      (derivedSubgroup M) A i0 j0 omega sigmaM mu xChar
      (fun k => (deltaSign k : Complex)) _h46 h45a homega h43b h43c h43d
      h47 hj hj1 hdegree
  have hsourcePair : Section1.scalarProduct M phi beta = 0 := by
    dsimp [phi, beta]
    rw [Section5.scalarProduct_sub_right_pf53,
      theorem_11_9_muColumn_sub_SHC_muEntry_scalarProduct_eq_ite_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
          zeta p q h11 hNotation hSHC hzeta i0 j,
      theorem_11_9_muColumn_sub_SHC_muEntry_scalarProduct_eq_ite_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 mu deltaSign omega sigma tau
          zeta p q h11 hNotation hSHC hzeta i0 j1]
    simp [hj, hj1]
  have htauPair : Section1.scalarProduct G (tau phi) (tau beta) = 0 := by
    rw [hTauIso phi beta hphiClass hbetaClass hphiSupport hbetaSupport]
    exact hsourcePair
  have hambientPair :
      Section1.scalarProduct G (tau phi)
          (sigma (omega i0 j) - sigma (omega i0 j1)) = 0 := by
    dsimp [beta] at himage
    rw [himage, Section1.scalarProduct_smul_right] at htauPair
    rcases
        Section10.deltaSign_eq_one_or_neg_one_of_section10FourSixNotationSupportedData
          hNotation j with hsign | hsign
    · simpa [hsign] using htauPair
    · simpa [hsign] using htauPair
  rw [Section5.scalarProduct_sub_right_pf53] at hambientPair
  exact sub_eq_zero.mp hambientPair


/-- Remaining source-facing Galois coefficient-constancy package for the
fixed-index PF `(11.9)(a)` norm step. This is the direct formal avatar of the
book line "by (3.9.b), `aᵢ₀ = a₁₀` and `a₀ⱼ = a₀₁`". -/
private theorem theorem_11_9_tau_axis_galois_coefficient_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
                    ∀ j, j ≠ j0 → a i0 j = a i0 j1 := by
    intro hi1 hj1 h11 hNotation hSHC hζ _hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    constructor
    · intro i hi
      simpa [a, ψ] using
        theorem_11_9_tau_axis_fixed_column_coefficient_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 i1 j0 μ δSign ω σ τ ζ p q
            hi1 h11 hNotation hSHC hζ i hi
    · intro j hj
      simpa [a, ψ] using
        theorem_11_9_tau_axis_fixed_row_coefficient_of_hypothesis
          M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 j1 μ δSign ω σ τ ζ p q
            hj1 h11 hNotation hSHC hζ j hj

/-- Remaining source-facing Galois package for the fixed-index PF `(11.9)(a)`
norm step after the formal projection-orthogonality and coefficient-to-swap
arguments have been split off. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 →
                    Section1.weightedFamilySum
                        (fun x : I × J => a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2)) =
                      Section1.weightedFamilySum
                        (fun x : I × J =>
                          if x = (i, j0) then a i1 j0
                          else if x = (i1, j0) then a i j0
                          else a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2))) ∧
                    ∀ j, j ≠ j0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i0, j) then a i0 j1
                            else if x = (i0, j1) then a i0 j
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    have hcoeff :=
      theorem_11_9_tau_axis_galois_coefficient_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    have hcoeff' :
        (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
          ∀ j, j ≠ j0 → a i0 j = a i0 j1 := by
      simpa [a, ψ] using hcoeff
    change
      ((∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        (∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))))
    rcases hcoeff' with ⟨hcolCoeff, hrowCoeff⟩
    constructor
    · intro i hi
      apply theorem_11_9_weightedFamilySum_congr_weights
      intro x
      by_cases hcell : x = (i, j0)
      · rw [hcell]
        simp [hcolCoeff i hi]
      · by_cases hseed : x = (i1, j0)
        · rw [hseed]
          simp [(hcolCoeff i hi).symm]
        · simp [hcell, hseed]
    · intro j hj
      apply theorem_11_9_weightedFamilySum_congr_weights
      intro x
      by_cases hcell : x = (i0, j)
      · rw [hcell]
        simp [hrowCoeff j hj]
      · by_cases hseed : x = (i0, j1)
        · rw [hseed]
          simp [(hrowCoeff j hj).symm]
        · simp [hcell, hseed]

/-- Remaining source-facing Galois/projection-orthogonality package for the
fixed-index PF `(11.9)(a)` norm step. The scalar-product nonzero fact with
`ζ - \bar ζ` is now proved separately from the local Section 10 isometry and
Schur orthogonality. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_orthogonal_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  let projection : Section1.ClassFunction G :=
                    Section1.weightedFamilySum
                      (fun x : I × J => a x.1 x.2)
                      (fun x : I × J => σ (ω x.1 x.2))
                  (∀ i, i ≠ i0 →
                    Section1.weightedFamilySum
                        (fun x : I × J => a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2)) =
                      Section1.weightedFamilySum
                        (fun x : I × J =>
                          if x = (i, j0) then a i1 j0
                          else if x = (i1, j0) then a i j0
                          else a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2))) ∧
                    (∀ j, j ≠ j0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i0, j) then a i0 j1
                            else if x = (i0, j1) then a i0 j
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2))) ∧
                      Section1.scalarProduct G projection
                        (τ (ζ - Section1.conjugateCharacter ζ)) = 0 := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    let projection : Section1.ClassFunction G :=
      Section1.weightedFamilySum
        (fun x : I × J => a x.1 x.2)
        (fun x : I × J => σ (ω x.1 x.2))
    have hswaps :=
      theorem_11_9_tau_axis_galois_projection_swap_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    change
      (∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        ∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) at hswaps
    rcases hswaps with ⟨hcolSwap, hrowSwap⟩
    have hprojection_orth :
        Section1.scalarProduct G projection
          (τ (ζ - Section1.conjugateCharacter ζ)) = 0 := by
      dsimp [projection, a, ψ]
      exact theorem_11_9_tau_projection_orthogonal_SHC_conjugate_gap_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ
    exact ⟨hcolSwap, hrowSwap, hprojection_orth⟩

/-- Source-facing Galois/scalar-product package for the fixed-index PF
`(11.9)(a)` norm step. The textbook proves the orthogonal-complement residual
is nonzero because `((μ₀ - ζ)^τ, (ζ - \bar ζ)^τ) ≠ 0`; this package asks for
that scalar-product nonzero fact and the orthogonality of the projected
Section 10 sum to the same test vector. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_scalar_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  let projection : Section1.ClassFunction G :=
                    Section1.weightedFamilySum
                      (fun x : I × J => a x.1 x.2)
                      (fun x : I × J => σ (ω x.1 x.2))
                  (∀ i, i ≠ i0 →
                    Section1.weightedFamilySum
                        (fun x : I × J => a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2)) =
                      Section1.weightedFamilySum
                        (fun x : I × J =>
                          if x = (i, j0) then a i1 j0
                          else if x = (i1, j0) then a i j0
                          else a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2))) ∧
                    (∀ j, j ≠ j0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i0, j) then a i0 j1
                            else if x = (i0, j1) then a i0 j
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2))) ∧
                      Section1.scalarProduct G ψ
                          (τ (ζ - Section1.conjugateCharacter ζ)) ≠ 0 ∧
                        Section1.scalarProduct G projection
                          (τ (ζ - Section1.conjugateCharacter ζ)) = 0 := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    let projection : Section1.ClassFunction G :=
      Section1.weightedFamilySum
        (fun x : I × J => a x.1 x.2)
        (fun x : I × J => σ (ω x.1 x.2))
    have hsource :=
      theorem_11_9_tau_axis_galois_projection_swap_orthogonal_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    change
      (∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        (∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) ∧
          Section1.scalarProduct G projection
            (τ (ζ - Section1.conjugateCharacter ζ)) = 0 at hsource
    rcases hsource with ⟨hcolSwap, hrowSwap, hprojection_orth⟩
    have hscalar_ne :
        Section1.scalarProduct G ψ (τ (ζ - Section1.conjugateCharacter ζ)) ≠ 0 := by
      dsimp [ψ]
      exact theorem_11_9_tau_muColumn_sub_SHC_conjugate_gap_scalarProduct_ne_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ
    exact ⟨hcolSwap, hrowSwap, hscalar_ne, hprojection_orth⟩

/-- Source-facing Galois/nonzero-complement package for the fixed-index PF
`(11.9)(a)` norm step. The formal Hilbert-space projection argument and the
separate source norm calculation below turn these source facts into the
projected norm bound; virtual-character closure turns nonzero residual into
the required norm gap. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_nonzero_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 →
                    Section1.weightedFamilySum
                        (fun x : I × J => a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2)) =
                      Section1.weightedFamilySum
                        (fun x : I × J =>
                          if x = (i, j0) then a i1 j0
                          else if x = (i1, j0) then a i j0
                          else a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2))) ∧
                    (∀ j, j ≠ j0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i0, j) then a i0 j1
                            else if x = (i0, j1) then a i0 j
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2))) ∧
                      ψ -
                          Section1.weightedFamilySum
                            (fun x : I × J => a x.1 x.2)
                            (fun x : I × J => σ (ω x.1 x.2)) ≠
                        0 := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    let projection : Section1.ClassFunction G :=
      Section1.weightedFamilySum
        (fun x : I × J => a x.1 x.2)
        (fun x : I × J => σ (ω x.1 x.2))
    have hsource :=
      theorem_11_9_tau_axis_galois_projection_swap_scalar_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    change
      (∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        (∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) ∧
          Section1.scalarProduct G ψ
              (τ (ζ - Section1.conjugateCharacter ζ)) ≠ 0 ∧
            Section1.scalarProduct G projection
              (τ (ζ - Section1.conjugateCharacter ζ)) = 0 at hsource
    rcases hsource with ⟨hcolSwap, hrowSwap, hscalar_ne, hprojection_orth⟩
    have hne :
        ψ - projection ≠ 0 :=
      theorem_11_9_projection_residual_ne_of_scalarProduct_ne
        ψ projection (τ (ζ - Section1.conjugateCharacter ζ))
        hscalar_ne hprojection_orth
    exact ⟨hcolSwap, hrowSwap, hne⟩

/-- Source-facing Galois/nonzero-complement package for the fixed-index PF
`(11.9)(a)` norm step. The formal Hilbert-space projection argument and the
separate source norm calculation below turn these source facts into the
projected norm bound. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_gap_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 →
                    Section1.weightedFamilySum
                        (fun x : I × J => a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2)) =
                      Section1.weightedFamilySum
                        (fun x : I × J =>
                          if x = (i, j0) then a i1 j0
                          else if x = (i1, j0) then a i j0
                          else a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2))) ∧
                    (∀ j, j ≠ j0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i0, j) then a i0 j1
                            else if x = (i0, j1) then a i0 j
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2))) ∧
                      1 ≤
                        Section5.cfNormSq
                          (ψ -
                            Section1.weightedFamilySum
                              (fun x : I × J => a x.1 x.2)
                              (fun x : I × J => σ (ω x.1 x.2))) := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    have hsource :=
      theorem_11_9_tau_axis_galois_projection_swap_nonzero_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    change
      (∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        (∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) ∧
          ψ -
              Section1.weightedFamilySum
                (fun x : I × J => a x.1 x.2)
                (fun x : I × J => σ (ω x.1 x.2)) ≠
            0 at hsource
    rcases hsource with ⟨hcolSwap, hrowSwap, hne⟩
    have hresVirt :
        Theory.Character.IsVirtualCharacter
          (ψ -
            Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) := by
      dsimp [ψ, a]
      exact theorem_11_9_tau_projection_residual_virtual_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ
    have hgap :
        1 ≤
          Section5.cfNormSq
            (ψ -
              Section1.weightedFamilySum
                (fun x : I × J => a x.1 x.2)
                (fun x : I × J => σ (ω x.1 x.2))) :=
      theorem_11_9_cfNormSq_ge_one_of_ne_zero_virtual hresVirt hne
    exact ⟨hcolSwap, hrowSwap, hgap⟩

/-- Source-facing Galois/nonzero-complement package for the fixed-index PF
`(11.9)(a)` norm step. The formal Hilbert-space projection argument below
turns these source facts into the projected norm bound. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_norm_gap_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 →
                    Section1.weightedFamilySum
                        (fun x : I × J => a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2)) =
                      Section1.weightedFamilySum
                        (fun x : I × J =>
                          if x = (i, j0) then a i1 j0
                          else if x = (i1, j0) then a i j0
                          else a x.1 x.2)
                        (fun x : I × J => σ (ω x.1 x.2))) ∧
                    (∀ j, j ≠ j0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i0, j) then a i0 j1
                            else if x = (i0, j1) then a i0 j
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2))) ∧
                      Section5.cfNormSq ψ = (q : ℝ) + 1 ∧
                        1 ≤
                          Section5.cfNormSq
                            (ψ -
                              Section1.weightedFamilySum
                                (fun x : I × J => a x.1 x.2)
                                (fun x : I × J => σ (ω x.1 x.2))) := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    have hsource :=
      theorem_11_9_tau_axis_galois_projection_swap_gap_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    have hψNorm : Section5.cfNormSq ψ = (q : ℝ) + 1 := by
      dsimp [ψ]
      exact theorem_11_9_tau_muColumn_sub_SHC_cfNormSq_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11 hNotation hSHC hζ
    change
      (∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        (∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) ∧
          1 ≤
            Section5.cfNormSq
              (ψ -
                Section1.weightedFamilySum
                  (fun x : I × J => a x.1 x.2)
                  (fun x : I × J => σ (ω x.1 x.2))) at hsource
    rcases hsource with ⟨hcolSwap, hrowSwap, hgap⟩
    exact ⟨hcolSwap, hrowSwap, hψNorm, hgap⟩

/-- Source-facing Galois/norm package for the fixed-index PF `(11.9)(a)` norm
step.

This is the exact source bridge left after the formal coefficient-extraction
lemma: the Galois argument gives projected-sum equalities that swap a fixed
non-base coefficient with the chosen seed coefficient on each axis, and it
also gives the projected norm bound coming from the nonzero orthogonal
complement. -/
private theorem theorem_11_9_tau_axis_galois_projection_swap_norm_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                    let ψ : Section1.ClassFunction G :=
                      τ (Section10.muColumn μ j0 - ζ)
                    let a : I → J → ℂ :=
                      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                    (∀ i, i ≠ i0 →
                      Section1.weightedFamilySum
                          (fun x : I × J => a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2)) =
                        Section1.weightedFamilySum
                          (fun x : I × J =>
                            if x = (i, j0) then a i1 j0
                            else if x = (i1, j0) then a i j0
                            else a x.1 x.2)
                          (fun x : I × J => σ (ω x.1 x.2))) ∧
                      (∀ j, j ≠ j0 →
                        Section1.weightedFamilySum
                            (fun x : I × J => a x.1 x.2)
                            (fun x : I × J => σ (ω x.1 x.2)) =
                          Section1.weightedFamilySum
                            (fun x : I × J =>
                              if x = (i0, j) then a i0 j1
                              else if x = (i0, j1) then a i0 j
                              else a x.1 x.2)
                            (fun x : I × J => σ (ω x.1 x.2))) ∧
                        Section5.cfNormSq
                            (Section1.weightedFamilySum
                              (fun x : I × J => a x.1 x.2)
                              (fun x : I × J => σ (ω x.1 x.2))) ≤
                          (q : ℝ) := by
    intro hi1 hj1 h11 hNotation hSHC hζ hR
    classical
    let ψ : Section1.ClassFunction G :=
      τ (Section10.muColumn μ j0 - ζ)
    let a : I → J → ℂ :=
      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
    have hsource :=
      theorem_11_9_tau_axis_galois_projection_swap_norm_gap_source_data_for_nonbase_indices_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
        hi1 hj1 h11 hNotation hSHC hζ hR
    change
      (∀ i, i ≠ i0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i, j0) then a i1 j0
              else if x = (i1, j0) then a i j0
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        (∀ j, j ≠ j0 →
          Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2)) =
            Section1.weightedFamilySum
              (fun x : I × J =>
                if x = (i0, j) then a i0 j1
                else if x = (i0, j1) then a i0 j
                else a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) ∧
          Section5.cfNormSq ψ = (q : ℝ) + 1 ∧
            1 ≤
              Section5.cfNormSq
                (ψ -
                  Section1.weightedFamilySum
                    (fun x : I × J => a x.1 x.2)
                    (fun x : I × J => σ (ω x.1 x.2))) at hsource
    rcases hsource with ⟨hcolSwap, hrowSwap, hψNorm, hgap⟩
    refine ⟨hcolSwap, hrowSwap, ?_⟩
    dsimp [a, ψ] at hgap ⊢
    exact
      theorem_11_9_tau_projection_cfNormSq_le_of_norm_gap_of_section10FourSixNotationData
        hNotation (τ (Section10.muColumn μ j0 - ζ)) q hψNorm hgap

/-- Source-facing Galois/norm package for the fixed-index PF `(11.9)(a)` norm
step.

The integerness of the displayed coefficients is formalized separately from
virtual-character closure. The projected-norm-to-coefficient-sum conversion is
formalized separately; the remaining textbook work here is the Galois constancy
of the two axes and the projected norm bound coming from the nonzero orthogonal
complement. -/
private theorem theorem_11_9_tau_axis_galois_norm_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                    let ψ : Section1.ClassFunction G :=
                      τ (Section10.muColumn μ j0 - ζ)
                    let a : I → J → ℂ :=
                      fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                    (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
                      (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
                        Section5.cfNormSq
                            (Section1.weightedFamilySum
                              (fun x : I × J => a x.1 x.2)
                              (fun x : I × J => σ (ω x.1 x.2))) ≤
                          (q : ℝ) := by
  intro hi1 hj1 h11 hNotation hSHC hζ hR
  classical
  let ψ : Section1.ClassFunction G := τ (Section10.muColumn μ j0 - ζ)
  let a : I → J → ℂ := fun i j => Section1.scalarProduct G ψ (σ (ω i j))
  have hsource :=
    theorem_11_9_tau_axis_galois_projection_swap_norm_source_data_for_nonbase_indices_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
      hi1 hj1 h11 hNotation hSHC hζ hR
  change
    (∀ i, i ≠ i0 →
      Section1.weightedFamilySum
          (fun x : I × J => a x.1 x.2)
          (fun x : I × J => σ (ω x.1 x.2)) =
        Section1.weightedFamilySum
          (fun x : I × J =>
            if x = (i, j0) then a i1 j0
            else if x = (i1, j0) then a i j0
            else a x.1 x.2)
          (fun x : I × J => σ (ω x.1 x.2))) ∧
      (∀ j, j ≠ j0 →
        Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2)) =
          Section1.weightedFamilySum
            (fun x : I × J =>
              if x = (i0, j) then a i0 j1
              else if x = (i0, j1) then a i0 j
              else a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ∧
        Section5.cfNormSq
            (Section1.weightedFamilySum
              (fun x : I × J => a x.1 x.2)
              (fun x : I × J => σ (ω x.1 x.2))) ≤
          (q : ℝ) at hsource
  rcases hsource with ⟨hcolSwap, hrowSwap, hprojectionBound⟩
  refine ⟨?_, ?_, hprojectionBound⟩
  · intro i hi
    change a i j0 = a i1 j0
    by_cases hii : i = i1
    · simp [hii]
    · have hcoeff :=
        theorem_11_9_tau_projection_coeff_eq_of_section10FourSixNotationData
          hNotation
          (fun x : I × J => a x.1 x.2)
          (fun x : I × J =>
            if x = (i, j0) then a i1 j0
            else if x = (i1, j0) then a i j0
            else a x.1 x.2)
          (hcolSwap i hi) (i, j0)
      simpa using hcoeff
  · intro j hj
    change a i0 j = a i0 j1
    by_cases hjj : j = j1
    · simp [hjj]
    · have hcoeff :=
        theorem_11_9_tau_projection_coeff_eq_of_section10FourSixNotationData
          hNotation
          (fun x : I × J => a x.1 x.2)
          (fun x : I × J =>
            if x = (i0, j) then a i0 j1
            else if x = (i0, j1) then a i0 j
            else a x.1 x.2)
          (hrowSwap j hj) (i0, j)
      simpa using hcoeff

/-- Source-facing arithmetic package for the fixed-index PF `(11.9)(a)` norm
step.

This wraps the remaining Galois/norm source package with the formal
virtual-character integrality of the three displayed coefficients. -/
private theorem theorem_11_9_tau_axis_norm_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
                    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
                      (∃ z : ℤ, a i1 j0 = (z : ℂ)) ∧
                        (∃ z : ℤ, a i0 j1 = (z : ℂ)) ∧
                          (∃ z : ℤ, a i1 j1 = (z : ℂ)) ∧
                            1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) +
                                ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) +
                                (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
                                  Complex.normSq (a i1 j1) ≤
                              (q : ℝ) := by
  intro hi1 hj1 h11 hNotation hSHC hζ hR
  classical
  let ψ : Section1.ClassFunction G := τ (Section10.muColumn μ j0 - ζ)
  let a : I → J → ℂ := fun i j => Section1.scalarProduct G ψ (σ (ω i j))
  have hsource :=
    theorem_11_9_tau_axis_galois_norm_source_data_for_nonbase_indices_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
      hi1 hj1 h11 hNotation hSHC hζ hR
  change (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
      Section5.cfNormSq
          (Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) ≤
        (q : ℝ) at hsource
  rcases hsource with ⟨hcolConst, hrowConst, hprojectionBound⟩
  have hprojection_norm :
      Section5.cfNormSq
          (Section1.weightedFamilySum
            (fun x : I × J => a x.1 x.2)
            (fun x : I × J => σ (ω x.1 x.2))) =
        ∑ x : I × J, Complex.normSq (a x.1 x.2) := by
    dsimp [a, ψ]
    exact
      theorem_11_9_tau_projection_cfNormSq_eq_coeff_normSq_sum_of_section10FourSixNotationData
        hNotation ψ
  have htotalBound :
      (∑ x : I × J, Complex.normSq (a x.1 x.2)) ≤ (q : ℝ) := by
    rw [← hprojection_norm]
    exact hprojectionBound
  have hbase :
      a i0 j0 = 1 := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_base_coefficient_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hrect :
      ∀ i i' j j', a i j + a i' j' = a i j' + a i' j := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_coefficients_rectangle_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hIcard : Fintype.card I = q := by
    rcases h11 with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    have hcard : Nat.card I = q := by
      calc
        Nat.card I = Nat.card W1 :=
          Section10.uniformMu_card_I_eq_card_W1_of_hypothesis_10_1_supported_data h10 hNotation
        _ = q := hqW1.symm
    simpa [Nat.card_eq_fintype_card] using hcard
  have hJcard : Fintype.card J = p := by
    rcases h11 with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    have hcard : Nat.card J = p := by
      calc
        Nat.card J = Nat.card W2 :=
          Section10.uniformMu_card_J_eq_card_W2_of_hypothesis_10_1_supported_data h10 hNotation
        _ = p := hpW2.symm
    simpa [Nat.card_eq_fintype_card] using hcard
  have hbound :
      1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) +
          ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) +
          (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
            Complex.normSq (a i1 j1) ≤
        (q : ℝ) :=
    theorem_11_9_axis_displayed_norm_bound_of_total_coeff_bound
      a i0 i1 j0 j1 p q hi1 hj1 hIcard hJcard hbase hrect hcolConst hrowConst
      htotalBound
  have h10int : ∃ z : ℤ, a i1 j0 = (z : ℂ) := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_sigma_omega_scalarProduct_int_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      i1 j0 h11 hNotation hSHC hζ
  have h01int : ∃ z : ℤ, a i0 j1 = (z : ℂ) := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_sigma_omega_scalarProduct_int_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      i0 j1 h11 hNotation hSHC hζ
  have h11int : ∃ z : ℤ, a i1 j1 = (z : ℂ) := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_sigma_omega_scalarProduct_int_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      i1 j1 h11 hNotation hSHC hζ
  exact ⟨hcolConst, hrowConst, h10int, h01int, h11int, hbound⟩

/-- Remaining fixed-index source data for the PF `(11.9)(a)` axis computation.

The first two fields are the Galois constancy of the two non-base axes. The
third is the norm-inequality exclusion of the non-base/non-base seed. The last
field is the remaining source seed value reached under the temporary assumption
`a₁₀ ≠ 0`; the base coefficient and rectangle relation then force `a₁₀ = 1`
formally before public `(11.8)` supplies the contradiction. -/
private theorem theorem_11_9_tau_axis_source_data_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let ψ : Section1.ClassFunction G :=
                    τ (Section10.muColumn μ j0 - ζ)
                  let a : I → J → ℂ :=
                    fun i j => Section1.scalarProduct G ψ (σ (ω i j))
                  (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
                    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
                      a i1 j1 = 0 ∧
                        (a i1 j0 ≠ 0 → a i0 j1 = 0) := by
  intro hi1 hj1 h11 hNotation hSHC hζ hR
  classical
  have hsource :=
    theorem_11_9_tau_axis_norm_source_data_for_nonbase_indices_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
      hi1 hj1 h11 hNotation hSHC hζ hR
  let ψ : Section1.ClassFunction G := τ (Section10.muColumn μ j0 - ζ)
  let a : I → J → ℂ := fun i j => Section1.scalarProduct G ψ (σ (ω i j))
  change (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
      (∃ z : ℤ, a i1 j0 = (z : ℂ)) ∧
        (∃ z : ℤ, a i0 j1 = (z : ℂ)) ∧
          (∃ z : ℤ, a i1 j1 = (z : ℂ)) ∧
            1 + ((q - 1 : ℕ) : ℝ) * Complex.normSq (a i1 j0) +
                ((p - 1 : ℕ) : ℝ) * Complex.normSq (a i0 j1) +
                (((p - 1 : ℕ) * (q - 1 : ℕ) : ℕ) : ℝ) *
                  Complex.normSq (a i1 j1) ≤
              (q : ℝ) at hsource
  rcases hsource with
    ⟨hcolConst, hrowConst, h10int, h01int, h11int, hbound⟩
  rcases theorem_11_3_arithmetic_data_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨hp, hq, hpodd, _hqodd, _hpq⟩
  rcases theorem_11_9_axis_norm_seed_of_integer_bound p q
      (a i1 j0) (a i0 j1) (a i1 j1) hp hpodd hq
      h10int h01int h11int hbound with
    ⟨hdiagSeed, hrowSeedOfNonzero⟩
  exact ⟨hcolConst, hrowConst, hdiagSeed, hrowSeedOfNonzero⟩

/-- Source axis computation for fixed non-base indices in PF `(11.9)(a)`.

This is the remaining textbook step after the formal existence of non-base row
and column indices has been extracted from the uniform data. -/
private theorem theorem_11_9_tau_axis_seed_values_for_nonbase_indices_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 i1 : I)
    (j0 j1 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    i1 ≠ i0 →
      j1 ≠ j0 →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                  let a : I → J → ℂ :=
                    fun i j =>
                      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                        (σ (ω i j))
                  (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
                    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
                      a i1 j0 = 0 ∧ a i0 j1 = 1 := by
  intro hi1 hj1 h11 hNotation hSHC hζ hR
  classical
  let ψ : Section1.ClassFunction G := τ (Section10.muColumn μ j0 - ζ)
  let a : I → J → ℂ := fun i j => Section1.scalarProduct G ψ (σ (ω i j))
  have hsource :=
    theorem_11_9_tau_axis_source_data_for_nonbase_indices_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
      hi1 hj1 h11 hNotation hSHC hζ hR
  change (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
      a i1 j1 = 0 ∧
        (a i1 j0 ≠ 0 → a i0 j1 = 0) at hsource
  rcases hsource with ⟨hcolConst, hrowConst, hdiagSeed, hrowSeedOfNonzero⟩
  have hbase :
      a i0 j0 = 1 := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_base_coefficient_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hrect :
      ∀ i i' j j', a i j + a i' j' = a i j' + a i' j := by
    dsimp [a, ψ]
    exact theorem_11_9_tau_coefficients_rectangle_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hnonorth :
      theorem_11_8_nonorthogonality R τ ζ (Section10.muColumn μ j0)
        (fun i : I => σ (ω i j0)) :=
    theorem_11_8 M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hcolSeed : a i1 j0 = 0 := by
    by_contra hne
    rcases theorem_11_9_base_column_indicator_of_axis_seed_nonzero
        a i0 i1 j0 j1 hi1 hj1 hbase hrect hcolConst hrowConst hdiagSeed
          hrowSeedOfNonzero hne with
      ⟨hcol, hzero⟩
    have horth :
        Section5.orthogonalToFinset R
          (ψ - Finset.sum Finset.univ (fun i : I => σ (ω i j0))) :=
      theorem_11_9_orthogonalToFinset_of_base_column_coefficients
        hNotation hR ψ a (fun _ _ => rfl) hcol hzero
    exact hnonorth (by simpa [ψ] using horth)
  have hrowSeed : a i0 j1 = 1 := by
    have h := hrect i1 i0 j1 j0
    rw [hdiagSeed, hbase, hcolSeed] at h
    simpa using h.symm
  exact ⟨hcolConst, hrowConst, hcolSeed, hrowSeed⟩

/-- Source seed values for the PF `(11.9)(a)` coefficient axes.

The book first uses Galois invariance to make each non-base part of the two
axes constant, then uses the norm inequality and the contradiction with public
`(11.8)` to identify those two constants as `0` and `1`. -/
private theorem theorem_11_9_tau_axis_seed_values_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              let a : I → J → ℂ :=
                fun i j =>
                  Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                    (σ (ω i j))
              ∃ i1 : I, ∃ j1 : J,
                i1 ≠ i0 ∧ j1 ≠ j0 ∧
                  (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
                    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
                      a i1 j0 = 0 ∧ a i0 j1 = 1 := by
  intro h11 hNotation hSHC hζ hR
  classical
  let a : I → J → ℂ :=
    fun i j =>
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j))
  rcases theorem_11_8_exists_initial_source_packages_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ p q
      h11 hNotation hSHC with
    ⟨d, n, δ, hUniform, _u, _hu, _S1τ, _τ₁, _hTrans, _hExt⟩
  rcases theorem_11_8_exists_ne_base_row_of_hypothesis (M := M) (MF := MF)
      (H := H) (U := U) (C := C) (H0 := H0) (W1 := W1) (W2 := W2)
      (S := S) (τ := τ) (j0 := j0) (μ := μ) (δSign := δSign)
      (p := p) (q := q) (d := d) (n := n) (δ := δ) i0 h11 hUniform with
    ⟨i1, hi1⟩
  rcases theorem_11_8_exists_ne_base_of_uniform hUniform with ⟨j1, hj1⟩
  have hsource :=
    theorem_11_9_tau_axis_seed_values_for_nonbase_indices_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 i1 j0 j1 μ δSign ω σ τ ζ p q
      hi1 hj1 h11 hNotation hSHC hζ hR
  change (∀ i, i ≠ i0 → a i j0 = a i1 j0) ∧
    (∀ j, j ≠ j0 → a i0 j = a i0 j1) ∧
      a i1 j0 = 0 ∧ a i0 j1 = 1 at hsource
  rcases hsource with ⟨hcolConst, hrowConst, hcolSeed, hrowSeed⟩
  exact ⟨i1, j1, hi1, hj1, hcolConst, hrowConst, hcolSeed, hrowSeed⟩

/-- Source axis values for the PF `(11.9)(a)` coefficient matrix.

This is the part of the book proof using Galois invariance, the norm
inequality, and public `(11.8)`: non-base entries in the base column vanish,
and the base row has coefficient `1` away from the base column. -/
private theorem theorem_11_9_tau_axis_values_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              let a : I → J → ℂ :=
                fun i j =>
                  Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                    (σ (ω i j))
              (∀ i, i ≠ i0 → a i j0 = 0) ∧
                ∀ j, j ≠ j0 → a i0 j = 1 := by
  intro h11 hNotation hSHC hζ hR
  classical
  let a : I → J → ℂ :=
    fun i j =>
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j))
  rcases theorem_11_9_tau_axis_seed_values_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR with
    ⟨i1, j1, _hi1, _hj1, hcolConst, hrowConst, hcolSeed, hrowSeed⟩
  change (∀ i, i ≠ i0 → a i j0 = 0) ∧ ∀ j, j ≠ j0 → a i0 j = 1
  refine ⟨?_, ?_⟩
  · intro i hi
    exact (hcolConst i hi).trans hcolSeed
  · intro j hj
    exact (hrowConst j hj).trans hrowSeed

/-- Source zero pattern for the PF `(11.9)(a)` coefficient matrix.

The book obtains this from the norm inequality and the contradiction with
public `(11.8)`: all non-base-row coefficients vanish. -/
private theorem theorem_11_9_tau_coefficients_zero_pattern_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              let a : I → J → ℂ :=
                fun i j =>
                  Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                    (σ (ω i j))
              (∀ i, i ≠ i0 → a i j0 = 0) ∧
                ∀ i j, i ≠ i0 → j ≠ j0 → a i j = 0 := by
  intro h11 hNotation hSHC hζ hR
  classical
  let a : I → J → ℂ :=
    fun i j =>
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j))
  have haxis := theorem_11_9_tau_axis_values_of_hypothesis
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    h11 hNotation hSHC hζ hR
  change (∀ i, i ≠ i0 → a i j0 = 0) ∧
    ∀ j, j ≠ j0 → a i0 j = 1 at haxis
  rcases haxis with ⟨hcolZero, hrowOne⟩
  have hbase : a i0 j0 = 1 := by
    dsimp [a]
    exact theorem_11_9_tau_base_coefficient_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hrect :
      ∀ i i' j j', a i j + a i' j' = a i j' + a i' j := by
    have hsource := theorem_11_9_tau_coefficients_rectangle_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
    change ∀ i i' j j', a i j + a i' j' = a i j' + a i' j at hsource
    exact hsource
  refine ⟨hcolZero, ?_⟩
  intro i j hi hj
  change a i j = 0
  have h := hrect i i0 j j0
  have h' : a i j + (1 : ℂ) = (0 : ℂ) + 1 := by
    simpa [hbase, hcolZero i hi, hrowOne j hj] using h
  have h'' := congrArg (fun z : ℂ => z - 1) h'
  simpa using h''

/-- Source-shape package for the coefficient calculation in PF `(11.9)(a)`.

The source proof supplies the base coefficient by PF `(2.7)`, the rectangle
relation by PF `(3.7)`, and the two vanishing statements by the norm argument
and the contradiction with public `(11.8)`. -/
private theorem theorem_11_9_tau_row_coefficient_shape_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              let a : I → J → ℂ :=
                fun i j =>
                  Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                    (σ (ω i j))
              a i0 j0 = 1 ∧
                (∀ i i' j j', a i j + a i' j' = a i j' + a i' j) ∧
                  (∀ i, i ≠ i0 → a i j0 = 0) ∧
                    (∀ i j, i ≠ i0 → j ≠ j0 → a i j = 0) := by
  intro h11 hNotation hSHC hζ hR
  let a : I → J → ℂ :=
    fun i j =>
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j))
  have hbase : a i0 j0 = 1 := by
    dsimp [a]
    exact theorem_11_9_tau_base_coefficient_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  have hrect :
      ∀ i i' j j', a i j + a i' j' = a i j' + a i' j := by
    have hsource := theorem_11_9_tau_coefficients_rectangle_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
    change ∀ i i' j j', a i j + a i' j' = a i j' + a i' j at hsource
    exact hsource
  have hzero :
      (∀ i, i ≠ i0 → a i j0 = 0) ∧
        ∀ i j, i ≠ i0 → j ≠ j0 → a i j = 0 := by
    have hsource := theorem_11_9_tau_coefficients_zero_pattern_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
    change (∀ i, i ≠ i0 → a i j0 = 0) ∧
      ∀ i j, i ≠ i0 → j ≠ j0 → a i j = 0 at hsource
    exact hsource
  exact ⟨hbase, hrect, hzero.1, hzero.2⟩

/-- Coefficient form of the PF `(11.9)(a)` source computation.

The source proof obtains these coefficients from the Galois invariance and
rectangle argument in PF `(3.9.b)` and `(3.7)`, together with the norm
contradiction using public `(11.8)`. -/
public theorem theorem_11_9_tau_row_coefficients_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              ∀ i j,
                Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
                    (σ (ω i j)) =
                  if i0 = i then 1 else 0 := by
  intro h11 hNotation hSHC hζ hR
  let a : I → J → ℂ :=
    fun i j =>
      Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ)) (σ (ω i j))
  have hshape := theorem_11_9_tau_row_coefficient_shape_of_hypothesis
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    h11 hNotation hSHC hζ hR
  change a i0 j0 = 1 ∧
    (∀ i i' j j', a i j + a i' j' = a i j' + a i' j) ∧
      (∀ i, i ≠ i0 → a i j0 = 0) ∧
        (∀ i j, i ≠ i0 → j ≠ j0 → a i j = 0) at hshape
  rcases hshape with ⟨hbase, hrect, hrowzero, hintzero⟩
  rcases theorem_11_8_exists_initial_source_packages_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ p q
      h11 hNotation hSHC with
    ⟨d, n, δ, hUniform, _u, _hu, _S1τ, _τ₁, _hTrans, _hExt⟩
  have hrow : ∃ i : I, i ≠ i0 :=
    theorem_11_8_exists_ne_base_row_of_hypothesis (M := M) (MF := MF) (H := H)
      (U := U) (C := C) (H0 := H0) (W1 := W1) (W2 := W2) (S := S)
      (τ := τ) (j0 := j0) (μ := μ) (δSign := δSign) (p := p) (q := q)
      (d := d) (n := n) (δ := δ) i0 h11 hUniform
  exact theorem_11_9_coefficients_eq_base_row_of_shape a i0 j0 hbase hrow hrect
    hrowzero hintzero

/-- PF `(11.9)(a)` identifies the scalar product of the residual
`(muColumn μ j0 - ζ)^τ` with every Section 10 ambient column sum. This is the
formal `±1` input used later in the PF `(11.9)(c)` scalar-product
calculation after PF `(5.8)` writes a non-base character as a signed column
sum plus an orthogonal term. -/
private theorem theorem_11_9_tau_muColumn_sub_SHC_omegaColumnSigma_scalarProduct_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 k : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section1.scalarProduct G
                (τ (Section10.muColumn μ j0 - ζ))
                (Section4Scratch.omegaColumnSigma σ ω k) = 1 := by
  intro h11 hNotation hSHC hζ hR
  classical
  have hcoeff :=
    theorem_11_9_tau_row_coefficients_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  unfold Section4Scratch.omegaColumnSigma
  have hsum_fun :
      ((∑ i : I, σ (ω i k) : Section1.ClassFunction G)) =
        fun g => ∑ i : I, σ (ω i k) g := by
    ext g
    simp
  rw [hsum_fun, Section1.scalarProduct_fintype_sum_right]
  calc
    (∑ i : I,
        Section1.scalarProduct G (τ (Section10.muColumn μ j0 - ζ))
          (σ (ω i k))) =
        ∑ i : I, if i0 = i then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          exact hcoeff i k
    _ = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro i _hi hi
            have hne : i0 ≠ i := fun hEq => hi hEq.symm
            simp [hne]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i0))

/-- PF `(11.9)(a)` in the PF10 sigma-irreducible form, reduced to the
coefficient computation isolated above. -/
private theorem theorem_11_9_sigma_row_orthogonality_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section10.orthogonalToSigmaIrreducibles W σ
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) := by
  intro h11 hNotation hSHC hζ hR
  exact theorem_11_9_sigma_row_orthogonality_of_tau_row_coefficients hNotation
    (theorem_11_9_tau_row_coefficients_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR)

/-- Convert the row-orthogonality source computation in PF `(11.9)(a)` from the
PF10 sigma-irreducible form to the public finset `R = (Irr W)^σ` form. -/
private theorem theorem_11_9_row_orthogonality_of_sigma_orthogonal
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    {M : Subgroup G}
    (W : Subgroup M)
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M) :
    transformedIrreducibleFamily R σ →
      Section10.orthogonalToSigmaIrreducibles W σ
        (τ (Section10.muColumn μ j0 - ζ) -
          Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) →
        Section5.orthogonalToFinset R
          (τ (Section10.muColumn μ j0 - ζ) -
            Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) := by
  intro hR hSigma
  exact orthogonalToFinset_of_transformedIrreducibleFamily hR hSigma

/-- Assemble the repaired public `(11.9)` statement from the remaining source
inputs: the row-orthogonality computation in `(11.9)(a)`, the fact that
`ζ ∈ S(HC)` has the character/degree data needed by `(10.9)`, and the source
elimination of case `(9.7.a)` plus Type IV. -/
private theorem theorem_11_9_outputs_of_source_data
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j)))) →
      (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.IsIrreducibleCharacterOnGroup ζ ∧
              Section1.degree ζ = (Nat.card W1 : ℂ)) →
        (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          (∃ u : ℕ,
            u = Nat.card U / Nat.card C ∧
              case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
            section16TypeIII M MF) →
          hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
            Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
              section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                Section5.orthogonalToFinset R
                  (τ (Section10.muColumn μ j0 - ζ) -
                    Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
                q > p ∧
                (∃ u : ℕ,
                  u = Nat.card U / Nat.card C ∧
                    case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
                section16TypeIII M MF := by
  intro hrow hchar hcase h11 hNotation hSHC hζ hR
  rcases hchar h11 hSHC hζ with ⟨hζIrr, hζDegree⟩
  rcases hcase h11 with ⟨hcaseB, htypeIII⟩
  exact ⟨hrow h11 hNotation hSHC hζ hR,
    theorem_11_9_q_gt_p_of_theorem_11_8
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR hζIrr hζDegree,
    hcaseB, htypeIII⟩

/-- Variant of the `(11.9)` source-output assembly helper after deriving the
degree part of the `ζ ∈ S(HC)` character bridge. The remaining character-family
input is only irreducibility of `ζ`. -/
private theorem theorem_11_9_outputs_of_source_data_of_irreducibility_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j)))) →
      (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section1.IsIrreducibleCharacterOnGroup ζ) →
        (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          (∃ u : ℕ,
            u = Nat.card U / Nat.card C ∧
              case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
            section16TypeIII M MF) →
          hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
            Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
              section11Subfamily (H ⊔ C) S SHC →
              ζ ∈ SHC →
                transformedIrreducibleFamily R σ →
                Section5.orthogonalToFinset R
                  (τ (Section10.muColumn μ j0 - ζ) -
                    Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
                q > p ∧
                (∃ u : ℕ,
                  u = Nat.card U / Nat.card C ∧
                    case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
                section16TypeIII M MF := by
  intro hrow hirr hcase
  refine theorem_11_9_outputs_of_source_data
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    hrow ?_ hcase
  intro h11 hSHC hζ
  exact ⟨hirr h11 hSHC hζ,
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ⟩

private theorem theorem_11_9_outputs_of_source_data_after_character_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j)))) →
        (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          ∀ a : ℕ,
            Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
              Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                False) →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
            ζ ∈ SHC →
              transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
              q > p ∧
              (∃ u : ℕ,
                u = Nat.card U / Nat.card C ∧
                  case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
              section16TypeIII M MF := by
  intro hrow hnoCaseA h11 hNotation hSHC hζ hR
  exact theorem_11_9_outputs_of_source_data_of_irreducibility_source
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    hrow
    (fun h11' hSHC' hζ' =>
      theorem_11_9_SHC_irreducible_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
        h11' hNotation hSHC' hζ')
    (fun h11' =>
      let hcaseB :=
        theorem_11_9_case_b_of_no_case_a M MF H U C H0 W1 W2 S τ p q h11'
          (hnoCaseA h11')
      ⟨hcaseB,
        by
          rcases hcaseB with ⟨u, _hu, hcaseBu⟩
          exact theorem_11_9_typeIII_of_case_b M MF H U C H0 W1 W2 S τ p q u
            h11' hcaseBu⟩)
    h11 hNotation hSHC hζ hR

private theorem theorem_11_9_outputs_of_source_data_after_numeric_case_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j)))) →
        (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          ∀ a : ℕ,
            Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
              Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                q ≤ a) →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
            ζ ∈ SHC →
              transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
              q > p ∧
              (∃ u : ℕ,
                u = Nat.card U / Nat.card C ∧
                  case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
              section16TypeIII M MF := by
  intro hrow hqle h11 hNotation hSHC hζ hR
  exact theorem_11_9_outputs_of_source_data_after_character_bridge
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    hrow
    (fun h11' =>
      theorem_11_9_no_case_a_of_q_le_parameter_bridge
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
        h11' hNotation hSHC hζ hR (hqle h11'))
    h11 hNotation hSHC hζ hR

/-- Variant of the `(11.9)` assembly whose remaining source inputs match the
textbook proof more closely: row orthogonality is supplied in the PF10
sigma-irreducible form, and case `(9.7.a)` is ruled out by proving
`q < u = a`. -/
private theorem theorem_11_9_outputs_of_source_data_after_source_bridges
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section10.orthogonalToSigmaIrreducibles W σ
              (τ (Section10.muColumn μ j0 - ζ) -
                Finset.sum Finset.univ (fun j : J => σ (ω i0 j)))) →
      (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
        ∀ a : ℕ,
          Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
            Section9.case_9_7_a_pairingVanishingData MF U H0 q →
              ∃ u : ℕ, 1 < u ∧ q ∣ u - 1 ∧ a = u) →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
            ζ ∈ SHC →
              transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
              q > p ∧
              (∃ u : ℕ,
                u = Nat.card U / Nat.card C ∧
                  case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
              section16TypeIII M MF := by
  intro hrowSigma hcaseQuot h11 hNotation hSHC hζ hR
  exact theorem_11_9_outputs_of_source_data_after_numeric_case_bridge
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    (fun h11' hNotation' hSHC' hζ' hR' =>
      theorem_11_9_row_orthogonality_of_sigma_orthogonal
        W R i0 j0 μ ω σ τ ζ hR' (hrowSigma h11' hNotation' hSHC' hζ'))
    (fun h11' =>
      theorem_11_9_q_le_parameter_of_quotient_source M MF U C H0 W1 W2 p q
        (hcaseQuot h11'))
    h11 hNotation hSHC hζ hR

private theorem theorem_11_9_outputs_of_source_data_after_quotient_arithmetic_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Section10.orthogonalToSigmaIrreducibles W σ
              (τ (Section10.muColumn μ j0 - ζ) -
                Finset.sum Finset.univ (fun j : J => σ (ω i0 j)))) →
      (hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
        ∀ a : ℕ,
          Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
            Section9.case_9_7_a_pairingVanishingData MF U H0 q →
              a = Nat.card U / Nat.card C) →
        hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
          Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
            section11Subfamily (H ⊔ C) S SHC →
            ζ ∈ SHC →
              transformedIrreducibleFamily R σ →
              Section5.orthogonalToFinset R
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
              q > p ∧
              (∃ u : ℕ,
                u = Nat.card U / Nat.card C ∧
                  case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
              section16TypeIII M MF := by
  intro hrowSigma hparameter_eq h11 hNotation hSHC hζ hR
  exact theorem_11_9_outputs_of_source_data_after_source_bridges
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    hrowSigma
    (fun h11' =>
      theorem_11_9_case_a_quotient_source_of_parameter_eq_card
        M MF H U C H0 W1 W2 S τ p q h11' (hparameter_eq h11'))
    h11 hNotation hSHC hζ hR

/-- Arithmetic tail of the PF `(11.9)(c)` scalar-product computation: once the
source calculation shows that the quotient ratio `u / a` is `1`, divisibility
turns this into `a = u`. -/
private theorem theorem_11_9_case_a_parameter_eq_quotient_of_div_eq_one
    (a u : ℕ) :
    a ∣ u →
      u / a = 1 →
        a = u := by
  intro hdiv hratio
  have hmul : u / a * a = u := Nat.div_mul_cancel hdiv
  rw [hratio] at hmul
  simpa using hmul

/-- Arithmetic form of the scalar-product unit equation in PF `(11.9)(c)`.

If the integer ratio `u / a` times another integer is `±1`, then the ratio is
`1`. -/
private theorem theorem_11_9_case_a_ratio_eq_one_of_scalar_unit_equation
    (a u : ℕ) :
    a ∣ u →
      (∃ ε z : ℤ,
        (ε = 1 ∨ ε = -1) ∧ (((u / a : ℕ) : ℤ) * z = ε)) →
        u / a = 1 := by
  intro _hdiv hunit
  rcases hunit with ⟨ε, z, hε, hmul⟩
  have hprod : (u / a) * z.natAbs = 1 := by
    have habs := congrArg Int.natAbs hmul
    rcases hε with rfl | rfl
    · have htemp : (u / a : ℕ) * z.natAbs = 1 := by
        have htemp1 : ((Nat.cast (u / a : ℕ) : ℤ) * z).natAbs = 1 := by
          simpa using habs
        rw [Int.natAbs_mul] at htemp1
        have htemp2 : (Nat.cast (u / a : ℕ) : ℤ).natAbs = (u / a : ℕ) :=
          Int.natAbs_natCast (u / a)
        rw [htemp2] at htemp1
        exact htemp1
      exact htemp
    · have htemp : (u / a : ℕ) * z.natAbs = 1 := by
        have htemp1 : ((Nat.cast (u / a : ℕ) : ℤ) * z).natAbs = 1 := by
          simpa using habs
        rw [Int.natAbs_mul] at htemp1
        have htemp2 : (Nat.cast (u / a : ℕ) : ℤ).natAbs = (u / a : ℕ) :=
          Int.natAbs_natCast (u / a)
        rw [htemp2] at htemp1
        exact htemp1
      exact htemp
  exact Nat.eq_one_of_mul_eq_one_right hprod

/-- Arithmetic extraction of `a ∣ u` from the PF `(9.8)` degree-divisibility
form `a ∣ q * u`.

In case `(9.7.a)`, the parameter `a` divides `p - 1`, hence `a < p`; part
`(11.9)(b)` gives `q > p`, so `a` is coprime to the prime `q`. -/
private theorem theorem_11_9_case_a_parameter_dvd_quotient_of_degree_dvd
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U C H0 W1 W2 : Subgroup G)
    (p q a u : ℕ) :
    Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
      q > p →
        a ∣ q * u →
          a ∣ u := by
  intro hcaseA hqgt hdegree
  have halt : a < p :=
    theorem_11_9_case_a_parameter_lt_p M MF U C H0 W1 W2 p q a hcaseA
  have ha_pos : 0 < a := by
    rcases hcaseA with
      ⟨_h92, _hH0MF, _hCentIn, _hp, hq, _hpdata, hdecomp, _hcard,
        _hadiv, _hembed⟩
    rcases hdecomp with
      ⟨_hnormal, _H, _hHcard, _hHnorm, _hInd, _hSup, hfactor, _hconj⟩
    have hqpos : 0 < q := hq.pos
    rcases hfactor ⟨0, hqpos⟩ with
      ⟨_hnormalC, ρ, _hcyc, hcardρ, _haction, _hker⟩
    rw [← hcardρ]
    exact Nat.card_pos (α := ρ.range)
  have hqprime : Nat.Prime q := by
    rcases hcaseA with
      ⟨_h92, _hH0MF, _hCentIn, _hp, hq, _hpdata, _hdecomp, _hcard,
        _hadiv, _hembed⟩
    exact hq
  have hqcop_a : q.Coprime a :=
    Nat.coprime_of_lt_prime (Nat.ne_of_gt ha_pos) (lt_trans halt hqgt) hqprime
  exact (Nat.Coprime.dvd_mul_left hqcop_a.symm).mp hdegree

/-- Convert the displayed complex scalar-product equation in PF `(11.9)(c)` to
the integer unit equation used by the arithmetic tail. -/
private theorem theorem_11_9_case_a_scalar_unit_equation_of_complex_source
    (a u : ℕ) :
    (∃ ε z : ℤ,
      (ε = 1 ∨ ε = -1) ∧
        ((0 : ℂ) = (ε : ℂ) - (((u / a : ℕ) : ℂ) * (z : ℂ)))) →
      ∃ ε z : ℤ,
        (ε = 1 ∨ ε = -1) ∧ (((u / a : ℕ) : ℤ) * z = ε) := by
  intro hsource
  rcases hsource with ⟨ε, z, hε, hcomplex⟩
  refine ⟨ε, z, hε, ?_⟩
  have hcomplex' : (((u / a : ℕ) : ℂ) * (z : ℂ)) = (ε : ℂ) := by
    have hsub : (ε : ℂ) - (((u / a : ℕ) : ℂ) * (z : ℂ)) = 0 := by
      simpa using hcomplex.symm
    exact (sub_eq_zero.mp hsub).symm
  have hcast : ((((u / a : ℕ) : ℤ) * z : ℤ) : ℂ) = (ε : ℂ) := by
    norm_num [Int.cast_mul] at hcomplex' ⊢
    exact hcomplex'
  exact_mod_cast hcast

/-- PF `(9.8)` divisibility extraction used in `(11.9)(c)`: the reducible
subfamily in the case-a character data contains a character of degree `q * u`,
and the first field of the same data says every such `S(H0)` character has
degree divisible by `a`. -/
private theorem theorem_11_9_case_a_degree_dvd_of_characterData
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U C H0 Uprime W1 W2 : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (p q a u : ℕ) :
    Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
      Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
        SH0 SH0C SH0U →
        a ∣ q * u := by
  intro hcaseA hchar
  have hp : Nat.Prime p := by
    rcases hcaseA with
      ⟨_h92, _hH0MF, _hC, hp, _hq, _hpdata, _hdecomp, _hcard, _hadiv,
        _hembed⟩
    exact hp
  rcases hchar with
    ⟨hdegreeDiv, _hunderlyingDiv, _hbarU, hreducible, _hlinHC, _hSH0U⟩
  rcases hreducible with ⟨R, hRcard, hred, _hRsubSH0C, _hlinear⟩
  rcases hred with ⟨hRsubSH0, hRdegree, _hRcomplete⟩
  have hRnonempty : R.Nonempty := by
    rw [← Finset.card_pos, hRcard]
    exact Nat.sub_pos_of_lt hp.one_lt
  rcases hRnonempty with ⟨χ, hχR⟩
  have hχSH0 : χ ∈ SH0 := hRsubSH0 hχR
  rcases hdegreeDiv χ hχSH0 with ⟨d, hd, had⟩
  have hχdegree : Section1.degree χ = ((q * u : ℕ) : ℂ) := (hRdegree χ hχR).2
  have hd_eq : d = q * u := by
    have hcast : (d : ℂ) = ((q * u : ℕ) : ℂ) := hd.symm.trans hχdegree
    exact_mod_cast hcast
  simpa [hd_eq] using had

/-- PF `(9.8.d)` extraction used in `(11.9)(c)`: the final field of the
case-a character data contains a positive lower-bound family of irreducibles
of degree `q * a`. -/
private theorem theorem_11_9_case_a_degree_qa_character_of_characterData
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF U C H0 Uprime W1 W2 : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (p q a u : ℕ) :
    Uprime = (_root_.commutator U).map U.subtype →
      Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
        Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
          SH0 SH0C SH0U →
          ∃ lam : Section1.ClassFunction M,
            lam ∈ SH0U ∧
              Section1.IsIrreducibleCharacterOnGroup lam ∧
                Section1.degree lam = ((q * a : ℕ) : ℂ) := by
  intro hUprimeEq hcaseA hchar
  have hcount_pos :
      0 < ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) :=
    Section9.case_9_7_a_count_lower_bound_pos_sec9
      M MF U W1 W2 H0 C Uprime p q a hcaseA hUprimeEq
  rcases hchar with
    ⟨_hdegreeDiv, _hunderlyingDiv, _hbarU, _hreducible, _hlinHC, hI⟩
  rcases hI with ⟨Iset, hI_subset, hI_card_ge, hI_degree⟩
  have hI_card_pos : 0 < Iset.card := lt_of_lt_of_le hcount_pos hI_card_ge
  rcases Finset.card_pos.mp hI_card_pos with ⟨lam, hlamI⟩
  rcases hI_degree lam hlamI with ⟨hlamIrr, hlamDegree⟩
  exact ⟨lam, hI_subset hlamI, hlamIrr, by simpa [Nat.cast_mul] using hlamDegree⟩


/-- PF9 kernel-induced subfamilies under Hypothesis `(11.2)` are subfamilies
of the original Section 10 family `S`. -/
private theorem theorem_11_kernel_family_subset_S_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 Y : Subgroup G)
    (S SY : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF Y SY →
        SY ⊆ S := by
  intro h11 hSY χ hχ
  have hderived : Section10.derivedInducedFamily M S := by
    rcases h11 with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    rcases h10 with
      ⟨_hMmax, _htype10, hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46,
        _h52⟩
    exact hderived
  have hderivedAmbient : ∀ χ : Section1.ClassFunction M,
      χ ∈ S ↔
        ∃ θ : Section1.ClassFunction ((ambientDerivedSubgroup M).subgroupOf M),
          Section1.IsIrreducibleCharacterOnGroup θ ∧
            θ ≠ Section1.principalCharacter ((ambientDerivedSubgroup M).subgroupOf M) ∧
            χ = Section1.inducedCF ((ambientDerivedSubgroup M).subgroupOf M) θ := by
    intro χ
    rw [section15_ambientDerived_subgroupOf_eq]
    exact hderived χ
  rcases hSY with ⟨_hYN, _hMFN, hmem⟩
  rcases (hmem χ).mp hχ with ⟨θ, hθirr, hθnotMF, _hθkerY, hχeq⟩
  have hθne :
      θ ≠ Section1.principalCharacter ((ambientDerivedSubgroup M).subgroupOf M) := by
    intro hθprincipal
    apply hθnotMF
    rw [hθprincipal]
    intro a
    rfl
  exact (hderivedAmbient χ).mpr ⟨θ, hθirr, hθne, hχeq⟩

/-- PF9 kernel-induced subfamilies under Hypothesis `(11.2)` inherit the
Section 5 nonkernel-family interface from the original Section 10 family. -/
private theorem theorem_11_inducedFromNonkernelFamily_of_kernel_family_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 Y : Subgroup G)
    (S SY : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF Y SY →
        Section5.inducedFromNonkernelFamily_statement
          (derivedSubgroup M) (derivedSubgroup M) SY := by
  intro h11 hSY χ hχ
  have hsub : SY ⊆ S :=
    theorem_11_kernel_family_subset_S_of_hypothesis
      M MF H U C H0 W1 W2 Y S SY τ p q h11 hSY
  rcases h11 with
    ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
      _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
  exact Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data h10 χ (hsub hχ)

/-- Kernel-induced PF9 subfamilies under Hypothesis `(11.2)` inherit the
Section 5.2(b) isometry package from the original Section 10 family. -/
private theorem theorem_11_hypothesis_5_2_b_of_kernel_family_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 Y : Subgroup G)
    (S SY : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF Y SY →
        Section5.hypothesis_5_2_b_statement SY τ := by
  intro h11 hSY
  have hsub : SY ⊆ S := by
    exact theorem_11_kernel_family_subset_S_of_hypothesis
      M MF H U C H0 W1 W2 Y S SY τ p q h11 hSY
  exact Section5.hypothesis_5_2_b_subset hsub
    (theorem_11_hypothesis_5_2_b_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11)

/-- Nonempty PF9 kernel-induced subfamilies under Hypothesis `(11.2)` inherit
the full PF `(5.2)` package from the original Section 10 family. -/
private theorem theorem_11_hypothesis_5_2_of_kernel_family_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 Y : Subgroup G)
    (S SY : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF Y SY →
        SY.Nonempty →
          Section5.hypothesis_5_2_statement SY τ := by
  intro h11 hSY hne
  have hsub : SY ⊆ S :=
    theorem_11_kernel_family_subset_S_of_hypothesis
      M MF H U C H0 W1 W2 Y S SY τ p q h11 hSY
  have hclosed : ∀ χ : Section1.ClassFunction M,
      χ ∈ SY → Section1.conjugateCharacter χ ∈ SY :=
    Section9.kernelInducedFamily_conjugationClosed_sec9
      M (ambientDerivedSubgroup M) MF Y SY hSY
  have h52 : Section5.hypothesis_5_2_statement S τ := by
    rcases h11 with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    rcases h10 with
      ⟨_hMmax, _htype10, _hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46,
        _hNotation10, h52⟩
    exact h52
  exact Section5.hypothesis_5_2_statement_subset hsub hne hclosed h52

/-- Assemble PF `(9.5)` for any PF9 kernel-induced subfamily under Hypothesis
`(11.2)`, once the Dade `A(M)` isometry is supplied.  The Section 5.2(b)
field is inherited from the original Section 10 family by the kernel-family
subfamily bridge above. -/
private theorem theorem_11_hypothesis_9_5_of_dade_kernel_family_bridge
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S SY : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.dadeIsometryRelativeToASet M U τ →
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SY →
          Section9.Hypothesis_9_5
            M MF U W1 W2 H0 C ((_root_.commutator C).map C.subtype) τ SY := by
  intro h11 hDade hKernel
  have h92q : Section9.hypothesis_9_2_statement M MF U W1 W2 q :=
    theorem_11_hypothesis_9_2_of_hypothesis M MF H U C H0 W1 W2 S τ p q h11
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    exact hqW1
  have h92 : Section9.hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := by
    simpa [hqW1] using h92q
  have hp : Nat.Prime p := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hp
  let hp' : Nat.Primes := ⟨p, hp⟩
  have h94 : Section9.hoReductionData M MF U W2 H0 hp' :=
    theorem_11_hoReductionData_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q hp h11
  have hCent : Section9.quotientCentralizerIn MF H0 U C :=
    theorem_11_quotientCentralizerIn_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have hBar : ∃ u : ℕ, Section9.quotientBarUCardinality U C u :=
    theorem_11_quotientBarUCardinality_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have h52b : Section5.hypothesis_5_2_b_statement SY τ :=
    theorem_11_hypothesis_5_2_b_of_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 H0 S SY τ p q h11 hKernel
  exact ⟨h92, ⟨hp', h94⟩, hCent, hBar,
    theorem_11_commutator_map_le C, rfl, hDade, hKernel, h52b⟩


/-- In the PF `(11.9)(c)` case-a branch, the subgroup `U'` supplied to PF
`(9.8)` is the Section 11 subgroup `C`, by public `(11.6)`. -/
private theorem theorem_11_9_case_a_Uprime_eq_C_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 Uprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Uprime = (_root_.commutator U).map U.subtype →
        Uprime = C := by
  intro h11 hUprime
  have hCeq : C = ambientDerivedSubgroup U :=
    (theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11).2.2.2
  calc
    Uprime = (_root_.commutator U).map U.subtype := hUprime
    _ = ambientDerivedSubgroup U := by
      rw [Subgroup.map_subtype_commutator, ← section12_ambientDerivedSubgroup_eq_commutator]
    _ = C := hCeq.symm

/-- Normalize the PF `(11.9)(c)` case-a data to the PF9 convention
`q = |W₁|`, which is the parameter shape used by `(9.11)`. -/
private theorem theorem_11_9_case_a_natCardW1_data_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 Uprime : Subgroup G)
    (S SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
        Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
          SH0 SH0C SH0U →
          Section9.case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a ∧
            Section9.case_9_7_a_characterData M MF U H0 C Uprime
              p (Nat.card W1) a u SH0 SH0C SH0U := by
  intro h11 hcaseA hchar
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    exact hqW1
  exact ⟨by simpa [hqW1] using hcaseA, by simpa [hqW1] using hchar⟩

/-- Package the active PF `(11.9)(c)` case-a data into the source-data shape
used by PF `(9.11)` for the family `S(C)`. -/
private theorem theorem_11_9_case_a_pf911_sourceData_of_characterData
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 Uprime : Subgroup G)
    (S SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
        Uprime = (_root_.commutator U).map U.subtype →
          Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
            Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
              (H0 ⊔ C) SH0C →
              Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                (H0 ⊔ Uprime) SH0U →
                Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                  SH0 SH0C SH0U →
                  Section9.theorem_9_11_case_a_sourceData
                    M MF U W1 W2 H0 C C SH0C := by
  intro h11 hcaseA hUprime hSH0 hSH0C hSH0U hchar
  rcases theorem_11_9_case_a_natCardW1_data_of_hypothesis
      M MF H U C H0 W1 W2 Uprime S SH0 SH0C SH0U τ p q a u h11 hcaseA hchar with
    ⟨hcaseA_W1, hchar_W1⟩
  exact Section9.theorem_9_11_case_a_sourceData_intro
    M MF U W1 W2 H0 C C Uprime SH0C SH0 SH0C SH0U p a u hcaseA_W1 hSH0C
    hUprime hSH0 hSH0C hSH0U hchar_W1

/-- Apply PF `(9.8)` once the three kernel-family inputs for case `(9.7.a)`
have been supplied. The quotient-cardinality parameter is normalized to the
Section 11 abbreviation `|U/C|`. -/
private theorem theorem_11_9_case_a_characterData_of_kernel_bridges
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (Uprime : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
        Uprime = (_root_.commutator U).map U.subtype →
          Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
            Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
              (H0 ⊔ C) SH0C →
              Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                (H0 ⊔ Uprime) SH0U →
                ∃ u : ℕ,
                  u = Nat.card U / Nat.card C ∧
                    Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                      SH0 SH0C SH0U := by
  intro h11 hcaseA hUprime hSH0 hSH0C hSH0U
  rcases theorem_11_quotientBarUCardinality_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨u, hBarU⟩
  have h98 := Section9.theorem_9_8
    M MF U W1 W2 H0 C Uprime p q a u SH0 SH0C SH0U
    hcaseA hBarU hUprime hSH0 hSH0C hSH0U
  have hu : u = Nat.card U / Nat.card C :=
    theorem_11_quotientBarUCardinality_eq_card_div U C u hBarU
  exact ⟨u, hu, h98.2⟩

/-- Once the base PF `(9.5)` kernel family `S(H₀)` is available, the two
larger kernel families used in PF `(9.8)` are just the canonical filtered
subfamilies. -/
private theorem theorem_11_9_case_a_kernel_subfamilies_of_base
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ)
    (SH0 : Finset (Section1.ClassFunction M)) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
        ∃ Uprime : Subgroup G,
          ∃ SH0C SH0U : Finset (Section1.ClassFunction M),
            Uprime = (_root_.commutator U).map U.subtype ∧
              Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                (H0 ⊔ C) SH0C ∧
              Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                (H0 ⊔ Uprime) SH0U := by
  intro h11 hSH0
  have hUleN : U ≤ ambientDerivedSubgroup M := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    exact hUleD
  have hCU : C ≤ U := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    rw [hCeq]
    exact inf_le_left
  have hCN : C ≤ ambientDerivedSubgroup M := hCU.trans hUleN
  have hH0N : H0 ≤ ambientDerivedSubgroup M := hSH0.1
  have hH0C_N : H0 ⊔ C ≤ ambientDerivedSubgroup M := sup_le hH0N hCN
  let SH0C : Finset (Section1.ClassFunction M) :=
    Section9.kernelInducedSubfamily_sec9 M (ambientDerivedSubgroup M) MF (H0 ⊔ C)
      SH0
  have hSH0C :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C)
        SH0C := by
    exact Section9.kernelInducedFamily_subfamily_of_le_sec9
      M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ C) SH0 hH0C_N le_sup_left hSH0
  let Uprime : Subgroup G := (_root_.commutator U).map U.subtype
  have hUprimeU : Uprime ≤ U := by
    intro x hx
    rcases hx with ⟨y, _hy, rfl⟩
    exact y.property
  have hUprimeN : Uprime ≤ ambientDerivedSubgroup M := hUprimeU.trans hUleN
  have hH0Uprime_N : H0 ⊔ Uprime ≤ ambientDerivedSubgroup M :=
    sup_le hH0N hUprimeN
  let SH0U : Finset (Section1.ClassFunction M) :=
    Section9.kernelInducedSubfamily_sec9 M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Uprime) SH0
  have hSH0U :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ Uprime) SH0U := by
    exact Section9.kernelInducedFamily_subfamily_of_le_sec9
      M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Uprime) SH0
      hH0Uprime_N le_sup_left hSH0
  exact ⟨Uprime, SH0C, SH0U, rfl, hSH0C, hSH0U⟩

/-- The base PF `(9.5)` kernel family `S(H₀)` needed in `(11.9)(c)` is the
subfamily of the Section 10 family induced from irreducibles of `M'` whose
source character is nontrivial on `MF`; `(11.7)` rewrites `H₀` to `1`. -/
private theorem theorem_11_9_case_a_base_kernel_family_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      ∃ SH0 : Finset (Section1.ClassFunction M),
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 := by
  classical
  intro h11
  have h11Full := h11
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11Full).2.2
  have hMFleD : MF ≤ ambientDerivedSubgroup M := by
    rcases h11 with
      ⟨_h10, hHMF, _htype, hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    simpa [hHMF] using hHleD
  have hH0leD : H0 ≤ ambientDerivedSubgroup M := by
    rw [hH0bot]
    exact bot_le
  have hderived : Section10.derivedInducedFamily M S := by
    rcases h11Full with
      ⟨h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    rcases h10 with
      ⟨_hMmax, _htype10, hderived, _hW1M, _hW2M, _hW12M, _hDade, _h46, _h52⟩
    exact hderived
  have hderivedAmbient : ∀ χ : Section1.ClassFunction M,
      χ ∈ S ↔
        ∃ θ : Section1.ClassFunction ((ambientDerivedSubgroup M).subgroupOf M),
          Section1.IsIrreducibleCharacterOnGroup θ ∧
            θ ≠ Section1.principalCharacter ((ambientDerivedSubgroup M).subgroupOf M) ∧
            χ = Section1.inducedCF ((ambientDerivedSubgroup M).subgroupOf M) θ := by
    intro χ
    rw [section15_ambientDerived_subgroupOf_eq]
    exact hderived χ
  let SH0 : Finset (Section1.ClassFunction M) :=
    S.filter fun χ =>
      ∃ θ : Section1.ClassFunction ((ambientDerivedSubgroup M).subgroupOf M),
        Section1.IsIrreducibleCharacterOnGroup θ ∧
          ¬ Section1.subgroupInKernel' θ ((MF.subgroupOf M).subgroupOf
            ((ambientDerivedSubgroup M).subgroupOf M)) ∧
          Section1.subgroupInKernel' θ ((H0.subgroupOf M).subgroupOf
            ((ambientDerivedSubgroup M).subgroupOf M)) ∧
          χ = Section1.inducedCF ((ambientDerivedSubgroup M).subgroupOf M) θ
  refine ⟨SH0, ?_⟩
  rw [Section9.kernelInducedFamily]
  refine ⟨hH0leD, hMFleD, ?_⟩
  intro χ
  constructor
  · intro hχ
    exact (Finset.mem_filter.mp hχ).2
  · intro hχ
    rcases hχ with ⟨θ, hθirr, hθnotMF, hθkerH0, hχeq⟩
    dsimp [SH0]
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨θ, hθirr, hθnotMF, hθkerH0, hχeq⟩⟩
    have hθne :
        θ ≠ Section1.principalCharacter ((ambientDerivedSubgroup M).subgroupOf M) := by
      intro hθprincipal
      apply hθnotMF
      rw [hθprincipal]
      intro a
      rfl
    exact (hderivedAmbient χ).mpr ⟨θ, hθirr, hθne, hχeq⟩

/-- In the PF `(11.9)(c)` case-a branch, `(11.6)` identifies the PF `(9.8)`
subgroup `U'` with `C`, so a character in `S(H₀ ⊔ U')` is also in
`S(H₀ ⊔ C)` for the aligned kernel-induced families. -/
private theorem theorem_11_9_case_a_mem_SH0C_of_mem_SH0U
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H0 C Uprime : Subgroup G)
    (SH0C SH0U : Finset (Section1.ClassFunction M))
    (χ : Section1.ClassFunction M) :
    Uprime = C →
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ C) SH0C →
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
          (H0 ⊔ Uprime) SH0U →
          χ ∈ SH0U →
            χ ∈ SH0C := by
  intro hUprimeC hSH0C hSH0U hχ
  rcases hSH0C with ⟨_hH0C, _hMF, hmemC⟩
  rcases hSH0U with ⟨_hH0U, _hMFU, hmemU⟩
  rw [hmemC]
  simpa [hUprimeC] using (hmemU χ).mp hχ

/-- The PF `(9.8.d)` character of degree `q*a` belongs to the PF `(9.11)`
initial degree subfamily after the Section 11 normalization `q = |W₁|` and
the `(11.6)` identification `U' = C`. -/
private theorem theorem_11_9_case_a_lambda_mem_degreeSubfamily_of_kernel_families
    {G : Type u}
    [Group G]
    [Finite G]
    (M MF H0 C Uprime W1 : Subgroup G)
    (SH0C SH0U : Finset (Section1.ClassFunction M))
    (lam : Section1.ClassFunction M)
    (q a : ℕ) :
    Uprime = C →
      q = Nat.card W1 →
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
          (H0 ⊔ C) SH0C →
          Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
            (H0 ⊔ Uprime) SH0U →
            lam ∈ SH0U →
              Section1.degree lam = ((q * a : ℕ) : ℂ) →
                lam ∈ Section9.degreeSubfamily_sec9 M SH0C (Nat.card W1 * a) := by
  intro hUprimeC hqW1 hSH0C hSH0U hlam hdegree
  have hlamSH0C :
      lam ∈ SH0C :=
    theorem_11_9_case_a_mem_SH0C_of_mem_SH0U
      M MF H0 C Uprime SH0C SH0U lam hUprimeC hSH0C hSH0U hlam
  exact (Section9.mem_degreeSubfamily_sec9 M SH0C (Nat.card W1 * a) lam).mpr
    ⟨hlamSH0C, by simpa [hqW1, Nat.cast_mul] using hdegree⟩

/-- Formal scalar-product algebra for the final PF `(11.9)(c)` line.

Once the source supplies the PF `(5.8)` formula for
`(muQu - (u/a)λ)^τ`, the orthogonality of `muColumn μ j0 - ζ` against that
source character, the already proved column-sum pairing, and the integer
scalar product with `λ^τ₂`, this lemma produces exactly the displayed
equation `0 = ε - (u/a) z`. -/
private theorem theorem_11_9_case_a_scalar_product_equation_of_pf58_formula
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    (M : Subgroup G)
    (ψ : Section1.ClassFunction G)
    (W : Subgroup M)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (lam muQu : Section1.ClassFunction M)
    (k : J)
    (u a : ℕ)
    (ε z : ℤ) :
    (ε = 1 ∨ ε = -1) →
      Section1.scalarProduct G ψ (τ (muQu - (((u / a : ℕ) : ℂ) • lam))) = 0 →
        τ (muQu - (((u / a : ℕ) : ℂ) • lam)) =
          (ε : ℂ) • Section4Scratch.omegaColumnSigma σ ω k -
            (((u / a : ℕ) : ℂ) • τ₂ lam) →
          Section1.scalarProduct G ψ (Section4Scratch.omegaColumnSigma σ ω k) = 1 →
            Section1.scalarProduct G ψ (τ₂ lam) = (z : ℂ) →
              (0 : ℂ) = (ε : ℂ) - (((u / a : ℕ) : ℂ) * (z : ℂ)) := by
  intro _hε horth hformula hcolumn hlam
  have hcalc :
      Section1.scalarProduct G ψ (τ (muQu - (((u / a : ℕ) : ℂ) • lam))) =
        (ε : ℂ) - (((u / a : ℕ) : ℂ) * (z : ℂ)) := by
    rw [hformula]
    rw [Section5.scalarProduct_sub_right_pf53]
    rw [Section1.scalarProduct_smul_right, Section1.scalarProduct_smul_right]
    rw [hcolumn, hlam]
    simp
  exact horth.symm.trans hcalc

/-- A degree-zero integral combination of two members of a family lies in
`Z[S,G#]`.  This is the formal agreement input needed in the PF `(11.9)(c)`
use of a coherent extension. -/
private theorem theorem_11_9_integerSpanOn_punctured_sub_nat_smul_of_degree
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (mu lam : Section1.ClassFunction M)
    (c : ℕ) :
    mu ∈ S →
      lam ∈ S →
        Section1.degree mu = (c : ℂ) * Section1.degree lam →
          Section5.integerSpanOn S Section5.puncturedSet (mu - (c : ℂ) • lam) := by
  intro hmu hlam hdegree
  refine ⟨?_, ?_⟩
  · have hmuSpan : Section5.integerSpan S mu :=
      Section5.integerSpan_of_mem S hmu
    have hlamSpan : Section5.integerSpan S lam :=
      Section5.integerSpan_of_mem S hlam
    have hsmul : Section5.integerSpan S ((c : ℂ) • lam) := by
      simpa using
        (Section5.integerSpan_zsmul (S := S) (φ := lam) (z := (c : ℤ)) hlamSpan)
    exact Section5.integerSpan_sub hmuSpan hsmul
  · have hdegree_eval : mu 1 = (c : ℂ) * lam 1 := by
      simpa [Section1.degree] using hdegree
    apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
    rw [Section1.degree]
    simp [Pi.sub_apply, Pi.smul_apply, hdegree_eval]

/-- If a coherent extension agrees with `τ` on `Z[S,G#]`, it agrees on the
degree-zero PF `(11.9)(c)` combination `μ - cλ`. -/
private theorem theorem_11_9_agrees_on_sub_nat_smul_of_degree
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (mu lam : Section1.ClassFunction M)
    (c : ℕ) :
    mu ∈ S →
      lam ∈ S →
        Section1.degree mu = (c : ℂ) * Section1.degree lam →
          Section5.agreesOnIntegerSpanOn S Section5.puncturedSet τ τ₂ →
            τ₂ (mu - (c : ℂ) • lam) = τ (mu - (c : ℂ) • lam) := by
  intro hmu hlam hdegree hagree
  exact hagree (mu - (c : ℂ) • lam)
    (theorem_11_9_integerSpanOn_punctured_sub_nat_smul_of_degree
      M S mu lam c hmu hlam hdegree)

/-- The PF `(11.9)(c)` divisibility `a ∣ u` turns the two source degrees
`qu` and `qa` into the exact degree-zero ratio used in the extension
agreement. -/
private theorem theorem_11_9_case_a_degree_muQu_eq_ratio_lambda_of_dvd
    {G : Type u}
    [Group G]
    [Finite G]
    (M : Subgroup G)
    (lam muQu : Section1.ClassFunction M)
    (q a u : ℕ) :
    a ∣ u →
      Section1.degree lam = ((q * a : ℕ) : ℂ) →
        Section1.degree muQu = ((q * u : ℕ) : ℂ) →
          Section1.degree muQu =
            (((u / a : ℕ) : ℂ) * Section1.degree lam) := by
  intro hdiv hlamDegree hmuDegree
  have hratio :
      ((q * u : ℕ) : ℂ) =
        (((u / a : ℕ) : ℂ) * ((q * a : ℕ) : ℂ)) := by
    have hmul : u / a * a = u := Nat.div_mul_cancel hdiv
    calc
      ((q * u : ℕ) : ℂ) = (q : ℂ) * (u : ℂ) := by norm_num [Nat.cast_mul]
      _ = (q : ℂ) * (((u / a : ℕ) : ℂ) * (a : ℂ)) := by
        congr 1
        exact_mod_cast hmul.symm
      _ = (((u / a : ℕ) : ℂ) * ((q * a : ℕ) : ℂ)) := by
        norm_num [Nat.cast_mul]
        ring
  calc
    Section1.degree muQu = ((q * u : ℕ) : ℂ) := hmuDegree
    _ = (((u / a : ℕ) : ℂ) * ((q * a : ℕ) : ℂ)) := hratio
    _ = (((u / a : ℕ) : ℂ) * Section1.degree lam) := by rw [hlamDegree]

/-- Formal PF `(5.8)` tail: once the extension sends the chosen `μ` to a
signed `ω`-column and agrees with `τ` on `μ - (u/a)λ`, the displayed
signed-column formula follows by linearity. -/
private theorem theorem_11_9_case_a_pf58_formula_of_extension_value
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    (M : Subgroup G)
    (W : Subgroup M)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (lam muQu : Section1.ClassFunction M)
    (k : J)
    (u a : ℕ)
    (ε : ℤ) :
    τ₂ (muQu - (((u / a : ℕ) : ℂ) • lam)) =
        τ (muQu - (((u / a : ℕ) : ℂ) • lam)) →
      τ₂ muQu = (ε : ℂ) • Section4Scratch.omegaColumnSigma σ ω k →
        τ (muQu - (((u / a : ℕ) : ℂ) • lam)) =
          (ε : ℂ) • Section4Scratch.omegaColumnSigma σ ω k -
            (((u / a : ℕ) : ℂ) • τ₂ lam) := by
  intro hagree hmuQu
  rw [← hagree]
  simp [map_sub, map_smul, hmuQu]

/-- Convert the signed-column alternative supplied by a PF `(5.8)` application
into the existential signed-image shape used by the active PF `(11.9)(c)`
source package.  The second alternative carries the non-base condition for its
target column as an explicit source input. -/
private theorem theorem_11_9_pf58_signed_image_of_signed_column_alternative
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    (M : Subgroup G)
    (W : Subgroup M)
    (j0 : J)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (muQu : Section1.ClassFunction M)
    (k : J) :
    k ≠ j0 →
      (δSign k = 1 ∨ δSign k = -1) →
        (τ₂ muQu = (δSign k : ℂ) • Section4Scratch.omegaColumnSigma σ ω k ∨
          ∃ j : J, j ≠ j0 ∧
            τ₂ muQu = (-(δSign k : ℂ)) •
              Section4Scratch.omegaColumnSigma σ ω j) →
          ∃ k' : J, k' ≠ j0 ∧
            ∃ ε : ℤ,
              (ε = 1 ∨ ε = -1) ∧
                τ₂ muQu =
                  (ε : ℂ) • Section4Scratch.omegaColumnSigma σ ω k' := by
  intro hk hsign hcases
  rcases hcases with hmain | ⟨j, hj, hconj⟩
  · exact ⟨k, hk, δSign k, hsign, hmain⟩
  · refine ⟨j, hj, -δSign k, ?_, ?_⟩
    · rcases hsign with hpos | hneg
      · right
        omega
      · left
        omega
    · simpa using hconj

/-- Apply PF `(5.8)` and convert its signed-column alternative to the active
PF `(11.9)(c)` existential image package.  The source still has to identify
the chosen `muQu` with a concrete non-base Section 10 column and show that the
conjugate-column branch, when it occurs, also targets a non-base column. -/
private theorem theorem_11_9_pf58_signed_image_of_theorem_5_8_source
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A : Set M)
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σM : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction M)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (xChar : J → Section1.ClassFunction (derivedSubgroup M))
    (τ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (H_A : G → Subgroup G)
    (SH0C : Finset (Section1.ClassFunction M))
    (irrWitness muQu : Section1.ClassFunction M)
    (k j : J) :
    Section4Scratch.hypothesis_4_6_supported_statement M
        (derivedSubgroup M)
        (W1.subgroupOf M)
        (W2.subgroupOf M)
        W
        (derivedSubgroup M)
        A
        i0
        j0
        ω
        σM
        σ
        μ
        xChar
        (fun j => (δSign j : ℂ))
        τ
        H_A →
      Section5.hypothesis_5_2_a_statement SH0C →
        Section5.inducedFromNonkernelFamily_statement
          (derivedSubgroup M) (derivedSubgroup M) SH0C →
        irrWitness ∈ SH0C →
          Section1.IsIrreducibleCharacterOnGroup irrWitness →
            muQu ∈ SH0C →
            muQu = Section10.muColumn μ k →
              k ≠ j0 →
                (δSign k = 1 ∨ δSign k = -1) →
                  Section1.conjugateCharacter (Section4Scratch.piColumn μ k) =
                    Section4Scratch.piColumn μ j →
                  j ≠ j0 →
                    Section7.isCoherentExtension SH0C τ τ₂ →
                      ∃ k' : J, k' ≠ j0 ∧
                        ∃ ε : ℤ,
                          (ε = 1 ∨ ε = -1) ∧
                            τ₂ muQu =
                              (ε : ℂ) •
                                Section4Scratch.omegaColumnSigma σ ω k' := by
  intro h46 h52a hInd hWitnessMem hWitnessIrr hmuQuSH0C hmuQuEq hk hsign
    hconj hj hExt
  have hIrrMem :
      ∃ X : SH0C,
        Section1.IsIrreducibleCharacterOnGroup (X : Section1.ClassFunction M) :=
    ⟨⟨irrWitness, hWitnessMem⟩, hWitnessIrr⟩
  have hmuPi : muQu = Section4Scratch.piColumn μ k := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using hmuQuEq
  have hmuColumnSH0C :
      Section4Scratch.piColumn μ k ∈ SH0C := by
    simpa [hmuPi] using hmuQuSH0C
  have h58 :=
    Section5.theorem_5_8_core
      (K := derivedSubgroup M)
      (W1 := W1.subgroupOf M)
      (W2 := W2.subgroupOf M)
      (W := W)
      (H := derivedSubgroup M)
      (A := A)
      (i0 := i0)
      (j0 := j0)
      (ω := ω)
      (σL := σM)
      (σ := σ)
      (piChar := μ)
      (xChar := xChar)
      (deltaSign := fun j => (δSign j : ℂ))
      (τ := τ)
      (S := SH0C)
      (Section5.theorem_5_3_b_core_context_of_supported_pf53 M h46)
      h52a hIrrMem hInd k hk hmuColumnSH0C j hconj τ₂ hExt.1 hExt.2.1
      hExt.2.2
  have hAlt :
      τ₂ muQu = (δSign k : ℂ) • Section4Scratch.omegaColumnSigma σ ω k ∨
        ∃ j' : J, j' ≠ j0 ∧
          τ₂ muQu = (-(δSign k : ℂ)) •
            Section4Scratch.omegaColumnSigma σ ω j' := by
    rcases h58 with hmain | hconjugate
    · left
      simpa [hmuPi] using hmain
    · right
      exact ⟨j, hj, by simpa [hmuPi] using hconjugate.1⟩
  exact theorem_11_9_pf58_signed_image_of_signed_column_alternative
    M W j0 δSign ω σ τ₂ muQu k hk hsign hAlt

/-- Apply PF `(5.8)` to the active kernel-induced family in `(11.9)(c)`.
The remaining source inputs are only the concrete non-base column
identification, its conjugate-column target, and the coherent extension. -/
private theorem theorem_11_9_pf58_signed_image_of_kernel_family_source
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SH0C : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (irrWitness muQu : Section1.ClassFunction M)
    (p q : ℕ)
    (k j : J) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
          irrWitness ∈ SH0C →
            Section1.IsIrreducibleCharacterOnGroup irrWitness →
              muQu ∈ SH0C →
              muQu = Section10.muColumn μ k →
                k ≠ j0 →
                  (δSign k = 1 ∨ δSign k = -1) →
                    Section1.conjugateCharacter (Section4Scratch.piColumn μ k) =
                      Section4Scratch.piColumn μ j →
                    j ≠ j0 →
                      Section7.isCoherentExtension SH0C τ τ₂ →
                        ∃ k' : J, k' ≠ j0 ∧
                          ∃ ε : ℤ,
                            (ε = 1 ∨ ε = -1) ∧
                              τ₂ muQu =
                                (ε : ℂ) •
                                  Section4Scratch.omegaColumnSigma σ ω k' := by
  intro h11 hNotation hSH0C hWitnessMem hWitnessIrr hmuQuSH0C hmuQuEq hk hsign
    hconj hj hExt
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with
    ⟨σM, xChar, H_A, H_A0, hFull⟩
  have h52 :
      Section5.hypothesis_5_2_statement SH0C τ :=
    theorem_11_hypothesis_5_2_of_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 (H0 ⊔ C) S SH0C τ p q h11 hSH0C
      ⟨irrWitness, hWitnessMem⟩
  rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) SH0C :=
    theorem_11_inducedFromNonkernelFamily_of_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 (H0 ⊔ C) S SH0C τ p q h11 hSH0C
  exact theorem_11_9_pf58_signed_image_of_theorem_5_8_source
    M W1 W2 W A i0 j0 μ δSign ω σM σ xChar τ τ₂ H_A SH0C irrWitness
    muQu k j hFull h52a hInd hWitnessMem hWitnessIrr hmuQuSH0C hmuQuEq hk
    hsign hconj hj hExt

/-- A coherent family supplies the Section 7 coherent extension used by PF
`(11.9)(c)`. -/
private theorem theorem_11_9_exists_isCoherentExtension_of_coherentFamily
    {G : Type u}
    [Group G]
    [Finite G]
    {M : Subgroup G}
    {S : Finset (Section1.ClassFunction M)}
    {τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G} :
    Section6.coherentFamily S τ →
      ∃ τ₂ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
        Section7.isCoherentExtension S τ τ₂ := by
  intro hcoh
  unfold Section6.coherentFamily Section5.definition_5_1_statement
    Section5.IsCoherentTriple at hcoh
  rcases hcoh with ⟨_hsrc, _hnonempty, τ₂, hIso, hVirt, hAgree⟩
  exact ⟨τ₂, hIso, hVirt, hAgree⟩

/-- PF `(9.11)` gives coherence first for the canonical family
`S(H₀ [C,C])`.  The active PF11 family `S(H₀ C)` is a nonempty subfamily of
it, so coherence restricts to the active family.  This is the source's
`apply: subset_coherent (Ptype_core_coherence ...)` step. -/
private theorem theorem_11_9_case_a_active_pf911_coherence
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 Uprime : Subgroup G)
    (S SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (muQu : Section1.ClassFunction M)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Uprime = C →
        q = Nat.card W1 →
          Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
            Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
              Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                (H0 ⊔ C) SH0C →
                Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                  (H0 ⊔ Uprime) SH0U →
                  Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                    SH0 SH0C SH0U →
                    muQu ∈ SH0C →
                      Section6.coherentFamily SH0C τ := by
  intro h11 hUprimeC hqW1 hcase hSH0 hSH0C hSH0U hchar hmuQu
  let Cprime : Subgroup G := (_root_.commutator C).map C.subtype
  let SH0Cprime : Finset (Section1.ClassFunction M) :=
    Section9.kernelInducedSubfamily_sec9 M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0
  have hCprimeC : Cprime ≤ C := by
    simpa [Cprime] using theorem_11_commutator_map_le C
  have hCU : C ≤ U :=
    (theorem_11_quotientCentralizerIn_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).1
  have hUderived : U ≤ ambientDerivedSubgroup M :=
    h11.2.2.2.2.1
  have hH0CprimeDerived : H0 ⊔ Cprime ≤ ambientDerivedSubgroup M :=
    sup_le hSH0.1 (hCprimeC.trans (hCU.trans hUderived))
  have hSH0Cprime :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
        (H0 ⊔ Cprime) SH0Cprime :=
    Section9.kernelInducedFamily_subfamily_of_le_sec9
      M (ambientDerivedSubgroup M) MF H0 (H0 ⊔ Cprime) SH0
      hH0CprimeDerived le_sup_left hSH0
  have hJoin : H0 ⊔ Cprime ≤ H0 ⊔ C :=
    sup_le_sup_left hCprimeC H0
  have hActiveSub : SH0C ⊆ SH0Cprime :=
    Section9.kernelInducedFamily_subset_of_le_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) (H0 ⊔ C)
      SH0Cprime SH0C hJoin hSH0Cprime hSH0C
  have hPrimeNonempty : SH0Cprime.Nonempty :=
    ⟨muQu, hActiveSub hmuQu⟩
  have hDade : Section9.dadeIsometryRelativeToASet M U τ :=
    theorem_11_dade_ASet_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11
  have h95 :
      Section9.Hypothesis_9_5 M MF U W1 W2 H0 C Cprime τ SH0 :=
    theorem_11_hypothesis_9_5_of_dade_kernel_family_bridge
      M MF H U C H0 W1 W2 S SH0 τ p q h11 hDade hSH0
  have h52prime : Section5.hypothesis_5_2_statement SH0Cprime τ :=
    theorem_11_hypothesis_5_2_of_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 (H0 ⊔ Cprime) S SH0Cprime τ p q
      h11 hSH0Cprime hPrimeNonempty
  have hcaseW1 :
      Section9.case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a := by
    simpa [hqW1] using hcase
  have hcharW1 :
      Section9.case_9_7_a_characterData M MF U H0 C Uprime p
        (Nat.card W1) a u SH0 SH0C SH0U := by
    simpa [hqW1] using hchar
  have hUprimeComm : Uprime = (_root_.commutator U).map U.subtype := by
    have hCeq : C = ambientDerivedSubgroup U :=
      (theorem_11_6 M MF H U C H0 W1 W2 S τ p q h11).2.2.2
    calc
      Uprime = C := hUprimeC
      _ = ambientDerivedSubgroup U := hCeq
      _ = (_root_.commutator U).map U.subtype := by
        rw [Subgroup.map_subtype_commutator,
          ← section12_ambientDerivedSubgroup_eq_commutator]
  have hPrimeCoherent : Section6.coherentFamily SH0Cprime τ := by
    simpa [Section9.coherentFamilyForT] using
      (Section9.theorem_9_11_case_a_coherence_source_core
        M MF U W1 W2 H0 C Cprime τ SH0 SH0Cprime SH0 SH0C SH0U
        p a u Uprime h95 hSH0Cprime h52prime hcaseW1 hUprimeComm
        hSH0 hSH0C hSH0U hcharW1)
  have h52active : Section5.hypothesis_5_2_statement SH0C τ :=
    theorem_11_hypothesis_5_2_of_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 (H0 ⊔ C) S SH0C τ p q
      h11 hSH0C ⟨muQu, hmuQu⟩
  rcases h52active with ⟨hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
  have hmuQuBar := h52a ⟨muQu, hmuQu⟩
  have hSpanNonempty :
      Section5.integerSpanOnNonempty SH0C Section5.puncturedSet :=
    Section5.integerSpanOnNonempty_of_conjugate_pair
      hmuQu hmuQuBar.1 hmuQuBar.2 (hsetup.2 ⟨muQu, hmuQu⟩)
  exact Section6.coherentFamily_mono hActiveSub hSpanNonempty hPrimeCoherent


private theorem theorem_11_9_case_a_exists_nonbase_muColumn_mem_reducible_family
    {G : Type u}
    [Group G]
    [Finite G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SH0 R : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
          R.card = p - 1 →
            Section9.reducibleCharacterSubfamilyData M SH0 R (q * u) →
              ∃ j : J, j ≠ j0 ∧ Section10.muColumn μ j ∈ R := by
  classical
  intro h11 hNotation hSH0 hRcard hRdata
  have h10 := h11.1
  have hp : Nat.Prime p := h11.2.2.2.2.2.2.2.2.1
  have hpW2 : p = Nat.card W2 := h11.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJcard : Nat.card J = Nat.card W2 :=
    Section10.uniformMu_card_J_eq_card_W2_of_hypothesis_10_1_supported_data h10 hNotation
  rcases Section10.supportedFourSixData_of_section10FourSixNotationSupportedData hNotation with
    ⟨σM, xChar, _H_A, _H_A0, hFull⟩
  rcases hFull with
    ⟨h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
      hFullRest⟩
  rcases hFullRest with
    ⟨hω, h43b, _h43c, _h43d, h45a, h45b, _hTauCyc, _hTauA0,
      _hTauIso, _hTauPunct, _hTauVirt, _hAmbientColumn⟩
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) S :=
    Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data h10
  let RedS : Finset (Section1.ClassFunction M) :=
    S.filter fun χ => ¬ Section1.IsIrreducibleCharacterOnGroup χ
  let Columns : Finset (Section1.ClassFunction M) :=
    (Finset.univ.erase j0).image (Section10.muColumn μ)
  have hRedSsubColumns : RedS ⊆ Columns := by
    intro χ hχ
    have hχpair :
        χ ∈ S ∧ ¬ Section1.IsIrreducibleCharacterOnGroup χ := by
      simpa [RedS] using hχ
    rcases Section5.theorem_5_3_b_nonbase_piColumn_pf53
        hω h43b h45a h45b hInd ⟨χ, hχpair.1⟩ hχpair.2 with
      ⟨j, hj, hχeq⟩
    apply Finset.mem_image.mpr
    refine ⟨j, by simp [hj], ?_⟩
    simpa [Section10.muColumn, Section4Scratch.piColumn] using hχeq.symm
  have hColumnInj : Function.Injective (Section10.muColumn μ) := by
    unfold Section10.muColumn
    exact Section5.piColumn_injective_pf58 hω h43b
  have hColumnsCard : Columns.card = p - 1 := by
    calc
      Columns.card = (Finset.univ.erase j0).card := by
        exact Finset.card_image_of_injective _ hColumnInj
      _ = Fintype.card J - 1 := by simp
      _ = Nat.card J - 1 := by rw [Nat.card_eq_fintype_card]
      _ = Nat.card W2 - 1 := by rw [hJcard]
      _ = p - 1 := by rw [hpW2]
  have hRedSCardLe : RedS.card ≤ p - 1 := by
    rw [← hColumnsCard]
    exact Finset.card_le_card hRedSsubColumns
  have hSH0subS : SH0 ⊆ S :=
    theorem_11_kernel_family_subset_S_of_hypothesis
      M MF H U C H0 W1 W2 H0 S SH0 τ p q h11 hSH0
  have hRsubRedS : R ⊆ RedS := by
    intro χ hχR
    have hχSH0 := hRdata.1 hχR
    have hχred := (hRdata.2.1 χ hχR).1
    simp [RedS, hSH0subS hχSH0, hχred]
  have hRedSCard : RedS.card = p - 1 := by
    have hle : p - 1 ≤ RedS.card := by
      rw [← hRcard]
      exact Finset.card_le_card hRsubRedS
    omega
  have hReqRedS : R = RedS :=
    Finset.eq_of_subset_of_card_le hRsubRedS (by rw [hRcard, hRedSCard])
  have hJgt : 1 < Fintype.card J := by
    rw [← Nat.card_eq_fintype_card, hJcard, ← hpW2]
    exact hp.one_lt
  rcases Fintype.exists_ne_of_one_lt_card hJgt j0 with ⟨j, hj⟩
  have hmuS : Section10.muColumn μ j ∈ S :=
    Section10.muColumn_mem_of_hypothesis_10_1_supported_and_section10FourSixNotationSupportedData
      h10 hNotation hj
  have hmuRed :
      ¬ Section1.IsIrreducibleCharacterOnGroup (Section10.muColumn μ j) := by
    simpa [Section10.muColumn, Section4Scratch.piColumn] using
      (Section5.piColumn_not_irreducible_pf53 h46 hω h43b j)
  have hmuRedS : Section10.muColumn μ j ∈ RedS := by
    simp [RedS, hmuS, hmuRed]
  exact ⟨j, hj, by simpa [hReqRedS] using hmuRedS⟩

/-- A character in the PF `(9.8.d)` family `S(H0 U')` cannot belong to
`S(HC)` in the PF `(11.9.c)` specialization `H0 = 1`, `U' = C`.  Otherwise
its `HC` kernel transfers through induction from `M'` and contradicts the
defining nonkernel condition on the inducing irreducible character. -/
private theorem theorem_11_9_case_a_lambda_ne_SHC_of_kernel_family
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 Uprime : Subgroup G)
    (S SHC SH0U : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ lam : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          Uprime = C →
            H0 = ⊥ →
              Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                (H0 ⊔ Uprime) SH0U →
                lam ∈ SH0U →
                  lam ≠ ζ := by
  intro h11 hSHC hζ hUprimeC hH0bot hSH0U hlam hEq
  have hlamSHC : lam ∈ SHC := by simpa [hEq] using hζ
  have hlamKerHC :
      Section1.subgroupInKernel' lam ((H ⊔ C).subgroupOf M) :=
    ((hSHC.2 lam).mp hlamSHC).2
  have hKernelC :
      Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF C SH0U := by
    simpa [hH0bot, hUprimeC] using hSH0U
  rcases hKernelC with ⟨_hCD, _hMFD, hmem⟩
  rcases (hmem lam).mp hlam with
    ⟨θ, hθirr, hθnotMF, _hθkerC, hlamInd⟩
  have hHCleD : H ⊔ C ≤ ambientDerivedSubgroup M := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, hHD, hUD, hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, _hqW1, _hPDef, _hOddAnd92⟩
    have hCU : C ≤ U := by
      rw [hCeq]
      exact inf_le_left
    exact sup_le hHD (hCU.trans hUD)
  have hHCsubD :
      (H ⊔ C).subgroupOf M ≤ (ambientDerivedSubgroup M).subgroupOf M := by
    intro x hx
    exact Subgroup.mem_subgroupOf.mpr (hHCleD (Subgroup.mem_subgroupOf.mp hx))
  have hHCnormal : ((H ⊔ C).subgroupOf M).Normal :=
    (theorem_11_3_core_normalities_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11).2
  have hDnormal : ((ambientDerivedSubgroup M).subgroupOf M).Normal := by
    simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
  let : ((H ⊔ C).subgroupOf M).Normal := hHCnormal
  let : ((ambientDerivedSubgroup M).subgroupOf M).Normal := hDnormal
  rcases hθirr with ⟨n, ρ, _hρirr, hθeq⟩
  subst θ
  have hIndKer :
      Section1.subgroupInKernel'
        (Section1.inducedCF ((ambientDerivedSubgroup M).subgroupOf M) ρ.character)
        ((H ⊔ C).subgroupOf M) := by
    exact Section1.subgroupInKernel'_of_eq hlamInd hlamKerHC
  have hSourceKer :
      Section1.subgroupInKernel' ρ.character
        (((H ⊔ C).subgroupOf M).subgroupOf
          ((ambientDerivedSubgroup M).subgroupOf M)) :=
    (Section1.proposition_1_6_a
      ((ambientDerivedSubgroup M).subgroupOf M) ((H ⊔ C).subgroupOf M)
      hHCsubD ρ).mpr hIndKer
  apply hθnotMF
  apply Section9.subgroupInKernel'_mono_sec9 _ hSourceKer
  intro x hx
  rcases h11 with ⟨_h10, hHMF, _hrest⟩
  apply Subgroup.mem_subgroupOf.mpr
  apply Subgroup.mem_sup_left
  rw [hHMF]
  exact Subgroup.mem_subgroupOf.mp hx


private theorem theorem_11_9_case_a_selected_muColumn_orthogonality
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 Uprime : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC SH0U : Finset (Section1.ClassFunction M))
    (i0 : I)
    (j0 j : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ lam : Section1.ClassFunction M)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            Uprime = C →
              H0 = ⊥ →
                Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                  (H0 ⊔ Uprime) SH0U →
                  lam ∈ SH0U →
                    Section1.IsIrreducibleCharacterOnGroup lam →
                      Section1.degree lam = ((q * a : ℕ) : ℂ) →
                        Section1.degree (Section10.muColumn μ j) =
                          ((q * u : ℕ) : ℂ) →
                          a ∣ u →
                            j ≠ j0 →
                              Section1.scalarProduct G
                                (τ (Section10.muColumn μ j0 - ζ))
                                (τ (Section10.muColumn μ j -
                                  (((u / a : ℕ) : ℂ) • lam))) = 0 := by
  intro h11 hNotation hSHC hζ hUprimeC hH0bot hSH0U hlamSH0U hlamIrr
    hlamDegree hmuDegree hdiv hj
  classical
  let α : Section1.ClassFunction M := Section10.muColumn μ j0 - ζ
  let β : Section1.ClassFunction M :=
    Section10.muColumn μ j - (((u / a : ℕ) : ℂ) • lam)
  have hNotation' := hNotation
  rcases Section10.derivedSupportedFourSixData_of_hypothesis_10_1_supported_data
      h11.1 hNotation with
    ⟨_σM, _xChar, _H_A, _H_A0, hFull⟩
  rcases hFull with
    ⟨h46, _hW2K, _h31, _hIso, _hVirt, _hClass, _hPrin, _h22A,
      hFullRest⟩
  rcases hFullRest with
    ⟨hω, h43b, _h43c, _h43d, h45a, h45b, _hTauCyc, _hTauA0,
      hTauIso, _hTauPunctured, _hTauVirt, _hPF39⟩
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ := by
    exact theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation' hSHC hζ
  have hζS : ζ ∈ S := theorem_11_8_SHC_subset_S hSHC hζ
  have hlamS : lam ∈ S :=
    theorem_11_kernel_family_subset_S_of_hypothesis
      M MF H U C H0 W1 W2 (H0 ⊔ Uprime) S SH0U τ p q h11 hSH0U hlamSH0U
  have hζlamNe : ζ ≠ lam := by
    exact (theorem_11_9_case_a_lambda_ne_SHC_of_kernel_family
      M MF H U C H0 W1 W2 Uprime S SHC SH0U τ ζ lam p q h11 hSHC hζ
      hUprimeC hH0bot hSH0U hlamSH0U).symm
  have hInd :
      Section5.inducedFromNonkernelFamily_statement
        (derivedSubgroup M) (derivedSubgroup M) S :=
    Section10.inducedFromNonkernelFamily_of_hypothesis_10_1_supported_data h11.1
  have hmu0mu :
      Section1.scalarProduct M (Section10.muColumn μ j0)
        (Section10.muColumn μ j) = 0 := by
    rw [Section10.muColumn]
    have hsum :
        ((∑ i : I, μ i j0 : Section1.ClassFunction M)) =
          fun x => ∑ i : I, μ i j0 x := by
      ext x
      simp
    rw [hsum, Section1.scalarProduct_fintype_sum_left]
    apply Finset.sum_eq_zero
    intro i _hi
    simpa [hj.symm] using
      (Section10.theorem_10_9_mu_entry_muColumn_supported
        hNotation' i j0 j)
  have hmu0lam :
      Section1.scalarProduct M (Section10.muColumn μ j0) lam = 0 := by
    rw [Section10.muColumn]
    have hsum :
        ((∑ i : I, μ i j0 : Section1.ClassFunction M)) =
          fun x => ∑ i : I, μ i j0 x := by
      ext x
      simp
    rw [hsum, Section1.scalarProduct_fintype_sum_left]
    apply Finset.sum_eq_zero
    intro i _hi
    have horth := Section5.scalarProduct_irreducible_piChar_eq_zero_pf53
      h46 hω h43b h45a h45b hInd ⟨lam, hlamS⟩ hlamIrr i j0
    simpa [Section1.scalarProduct_star_swap] using congrArg star horth
  have hζmu :
      Section1.scalarProduct M ζ (Section10.muColumn μ j) = 0 := by
    rw [Section10.muColumn]
    have hsum :
        ((∑ i : I, μ i j : Section1.ClassFunction M)) =
          fun x => ∑ i : I, μ i j x := by
      ext x
      simp
    rw [hsum, Section1.scalarProduct_fintype_sum_right]
    apply Finset.sum_eq_zero
    intro i _hi
    exact Section5.scalarProduct_irreducible_piChar_eq_zero_pf53
      h46 hω h43b h45a h45b hInd ⟨ζ, hζS⟩ hζIrr i j
  have hζlam : Section1.scalarProduct M ζ lam = 0 := by
    rcases Section10.hypothesis_5_2_of_hypothesis_10_1_supported_data h11.1 with
      ⟨_hsetup, _R, _h52a, _h52b, h52c, _h52d, _h52e⟩
    exact h52c hζS hlamS hζlamNe
  have hSource : Section1.scalarProduct M α β = 0 := by
    dsimp [α, β]
    rw [Section5.scalarProduct_sub_left_pf53, Section5.scalarProduct_sub_right_pf53,
      Section5.scalarProduct_sub_right_pf53, Section1.scalarProduct_smul_right,
      Section1.scalarProduct_smul_right, hmu0mu, hmu0lam, hζmu, hζlam]
    simp
  have hdegreeRatio :
      Section1.degree (Section10.muColumn μ j) =
        (((u / a : ℕ) : ℂ) * Section1.degree lam) :=
    theorem_11_9_case_a_degree_muQu_eq_ratio_lambda_of_dvd
      M lam (Section10.muColumn μ j) q a u hdiv hlamDegree hmuDegree
  have hβdegree : Section1.degree β = 0 := by
    dsimp [β]
    change Section1.degree (Section10.muColumn μ j) -
      (((u / a : ℕ) : ℂ) * Section1.degree lam) = 0
    rw [hdegreeRatio]
    ring
  have hmuClass : ∀ k : J, Section1.IsClassFunction (Section10.muColumn μ k) := by
    intro k x g
    rw [Section10.muColumn]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _hi =>
      Section10.isClassFunction_of_isIrreducibleCharacterOnGroup
        (Section10.muEntry_irreducible_of_section10FourSixNotationSupportedData
          hNotation i k) x g)
  have hζClass : Section1.IsClassFunction ζ :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup hζIrr
  have hlamClass : Section1.IsClassFunction lam :=
    Section10.isClassFunction_of_isIrreducibleCharacterOnGroup hlamIrr
  have hαClass : Section1.IsClassFunction α := by
    intro x g
    dsimp [α]
    simp [hmuClass j0 x g, hζClass x g]
  have hβClass : Section1.IsClassFunction β := by
    intro x g
    dsimp [β]
    simp [hmuClass j x g, hlamClass x g]
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hαsupp :
      Section1.supportedOn α
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) := by
    dsimp [α]
    exact Section10.theorem_10_9_candidate_supportedOn_primeDadeA0_supported
      h11.1 hNotation' rfl hζS hζIrr hζDegree
  have hlamDerived :
      Section1.supportedOn lam ((derivedSubgroup M : Subgroup M) : Set M) :=
    Section10.supportedOn_derivedSubgroup_of_mem_hypothesis_10_1_supported_data_local
      h11.1 hlamS
  have hsmulLamDerived :
      Section1.supportedOn (((u / a : ℕ) : ℂ) • lam)
        ((derivedSubgroup M : Subgroup M) : Set M) := by
    rw [Section1.supportedOn_iff] at hlamDerived ⊢
    intro x hx
    simp [hlamDerived x hx]
  have hβDerived :
      Section1.supportedOn β ((derivedSubgroup M : Subgroup M) : Set M) := by
    dsimp [β]
    exact Section5.supportedOn_sub
      (Section10.muColumn_supportedOn_derived_of_section10FourSixNotationSupportedData
        hNotation' j)
      hsmulLamDerived
  have hβsupp :
      Section1.supportedOn β
        (Section4Scratch.primeDadeA0Set
          (W1.subgroupOf M) (W2.subgroupOf M) W A) :=
    Section10.supportedOn_primeDadeA0_of_supportedOn_derivedSubgroup_degree_zero
      hNotation'
        (Section10.hypothesis_4_6_derived_of_hypothesis_10_1_supported_data
          h11.1 hNotation')
      hβClass hβDerived hβdegree
  exact (hTauIso α β hαClass hβClass hαsupp hβsupp).trans hSource

/-- Remaining PF `(11.9)(c)` character calculation after PF `(9.11)`
coherence.  This is the source orthogonality together with the PF `(5.8)`
signed-column image; coherence itself is proved above by restricting the
canonical PF9 coherent family. -/
private theorem theorem_11_9_case_a_pf58_orthogonality_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (Uprime : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (lam : Section1.ClassFunction M)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          transformedIrreducibleFamily R σ →
            Uprime = C →
              H0 = ⊥ →
                q = Nat.card W1 →
                  Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                    SH0 →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ C) SH0C →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ Uprime) SH0U →
                    Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                      SH0 SH0C SH0U →
                      Section9.theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C C
                        SH0C →
                      lam ∈ SH0U →
                        Section1.IsIrreducibleCharacterOnGroup lam →
                          Section1.degree lam = ((q * a : ℕ) : ℂ) →
                            ∀ τ₂ :
                                Section1.ClassFunction M →ₗ[ℂ]
                                  Section1.ClassFunction G,
                              Section7.isCoherentExtension SH0C τ τ₂ →
                                ∃ muJ : Section1.ClassFunction M,
                                  muJ ∈ SH0C ∧
                                    Section1.degree muJ = ((q * u : ℕ) : ℂ) ∧
                                      Section9.inducedFromLinearCharacterOfHC M MF C muJ ∧
                                        ∃ k : J, k ≠ j0 ∧
                                          ∃ ε : ℤ,
                                            (ε = 1 ∨ ε = -1) ∧
                                              Section1.scalarProduct G
                                                (τ (Section10.muColumn μ j0 - ζ))
                                                (τ (muJ -
                                                  (((u / a : ℕ) : ℂ) • lam))) = 0 ∧
                                              τ₂ muJ =
                                                (ε : ℂ) •
                                                  Section4Scratch.omegaColumnSigma σ ω k := by
  intro h11 hNotation hSHC hζ hR hUprimeC hH0bot _hqW1 hcaseA hSH0 hSH0C
    hSH0U hchar _hPF911source hlamSH0U hlamIrr hlamDegree τ₂ hExt
  rcases hchar.2.2.2.1 with ⟨Rred, hRcard, hRdata, hRsubSH0C, hRlinear⟩
  rcases theorem_11_9_case_a_exists_nonbase_muColumn_mem_reducible_family
      M MF H U C H0 W1 W2 W A A0 S SH0 Rred i0 j0 μ δSign ω σ τ p q u
      h11 hNotation hSH0 hRcard hRdata with
    ⟨j, hj, hmuR⟩
  let muJ : Section1.ClassFunction M := Section10.muColumn μ j
  have hmuSH0C : muJ ∈ SH0C := hRsubSH0C hmuR
  have hmuDegree : Section1.degree muJ = ((q * u : ℕ) : ℂ) :=
    (hRdata.2.1 muJ hmuR).2
  have hmuLinear : Section9.inducedFromLinearCharacterOfHC M MF C muJ :=
    hRlinear muJ hmuR
  have hζIrr : Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ
  have hζDegree : Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q h11 hSHC hζ
  have hqgt : q > p :=
    theorem_11_9_q_gt_p_of_theorem_11_8
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR hζIrr hζDegree
  have hdegreeDvd : a ∣ q * u :=
    theorem_11_9_case_a_degree_dvd_of_characterData
      M MF U C H0 Uprime W1 W2 SH0 SH0C SH0U p q a u hcaseA hchar
  have hdiv : a ∣ u :=
    theorem_11_9_case_a_parameter_dvd_quotient_of_degree_dvd
      M MF U C H0 W1 W2 p q a u hcaseA hqgt hdegreeDvd
  have horth :
      Section1.scalarProduct G
        (τ (Section10.muColumn μ j0 - ζ))
        (τ (muJ - (((u / a : ℕ) : ℂ) • lam))) = 0 := by
    exact theorem_11_9_case_a_selected_muColumn_orthogonality
      M MF H U C H0 W1 W2 Uprime W A A0 S SHC SH0U i0 j0 j μ δSign ω σ τ
      ζ lam p q a u h11 hNotation hSHC hζ hUprimeC hH0bot hSH0U hlamSH0U
      hlamIrr hlamDegree hmuDegree hdiv hj
  rcases Section10.exists_conjugate_muColumn_index_of_section10FourSixNotationSupportedData
      hNotation hj with
    ⟨j', hj', hconj, _hne⟩
  have hsign :=
    Section10.deltaSign_eq_one_or_neg_one_of_section10FourSixNotationSupportedData
      hNotation j
  have hlamSH0C : lam ∈ SH0C :=
    theorem_11_9_case_a_mem_SH0C_of_mem_SH0U
      M MF H0 C Uprime SH0C SH0U lam hUprimeC hSH0C hSH0U hlamSH0U
  rcases theorem_11_9_pf58_signed_image_of_kernel_family_source
      M MF H U C H0 W1 W2 W A A0 S SH0C i0 j0 μ δSign ω σ τ τ₂ lam muJ
      p q j j' h11 hNotation hSH0C hlamSH0C hlamIrr hmuSH0C rfl hj hsign
      (by simpa [muJ, Section10.muColumn, Section4Scratch.piColumn] using hconj)
      hj' hExt with
    ⟨k, hk, ε, hε, hsigned⟩
  exact ⟨muJ, hmuSH0C, hmuDegree, hmuLinear, k, hk, ε, hε, horth, hsigned⟩

/-- Remaining source inputs for the PF `(11.9)(c)` use of PF `(5.8)`.

This wrapper chooses the coherent extension from the PF `(9.11)` coherence
source and carries forward the PF `(5.8)` signed image and source
orthogonality. -/
private theorem theorem_11_9_case_a_pf58_extension_inputs_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (Uprime : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (lam : Section1.ClassFunction M)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          transformedIrreducibleFamily R σ →
            Uprime = C →
              H0 = ⊥ →
                q = Nat.card W1 →
                  Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                    SH0 →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ C) SH0C →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ Uprime) SH0U →
                    Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                      SH0 SH0C SH0U →
                      Section9.theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C C
                        SH0C →
                      lam ∈ SH0U →
                        Section1.IsIrreducibleCharacterOnGroup lam →
                          Section1.degree lam = ((q * a : ℕ) : ℂ) →
                            ∃ τ₂ :
                                Section1.ClassFunction M →ₗ[ℂ]
                                  Section1.ClassFunction G,
                              Section7.isCoherentExtension SH0C τ τ₂ ∧
                                ∃ muJ : Section1.ClassFunction M,
                                  muJ ∈ SH0C ∧
                                    Section1.degree muJ = ((q * u : ℕ) : ℂ) ∧
                                      Section9.inducedFromLinearCharacterOfHC M MF C muJ ∧
                                        ∃ k : J, k ≠ j0 ∧
                                          ∃ ε : ℤ,
                                            (ε = 1 ∨ ε = -1) ∧
                                              Section1.scalarProduct G
                                                (τ (Section10.muColumn μ j0 - ζ))
                                                (τ (muJ -
                                                  (((u / a : ℕ) : ℂ) • lam))) = 0 ∧
                                              τ₂ muJ =
                                                (ε : ℂ) •
                                                  Section4Scratch.omegaColumnSigma σ ω k := by
  intro _h11 _hNotation _hSHC _hζ _hR _hUprimeC _hH0bot _hqW1 _hcaseA _hSH0
    _hSH0C _hSH0U _hchar _hPF911source
    _hlamSH0U _hlamIrr _hlamDegree
  have hlamSH0C : lam ∈ SH0C :=
    theorem_11_9_case_a_mem_SH0C_of_mem_SH0U
      M MF H0 C Uprime SH0C SH0U lam _hUprimeC _hSH0C _hSH0U _hlamSH0U
  have hcoh : Section6.coherentFamily SH0C τ :=
    theorem_11_9_case_a_active_pf911_coherence
      M MF H U C H0 W1 W2 Uprime S SH0 SH0C SH0U τ lam p q a u
      _h11 _hUprimeC _hqW1 _hcaseA _hSH0 _hSH0C _hSH0U _hchar
      hlamSH0C
  have hpf58 := theorem_11_9_case_a_pf58_orthogonality_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ Uprime
      SH0 SH0C SH0U lam p q a u _h11 _hNotation _hSHC _hζ _hR _hUprimeC
      _hH0bot _hqW1 _hcaseA _hSH0 _hSH0C _hSH0U _hchar _hPF911source
      _hlamSH0U _hlamIrr _hlamDegree
  rcases theorem_11_9_exists_isCoherentExtension_of_coherentFamily
      (M := M) (S := SH0C) (τ := τ) hcoh with
    ⟨τ₂, hExt⟩
  exact ⟨τ₂, hExt, hpf58 τ₂ hExt⟩

/-- Remaining source package for the PF `(11.9)(c)` use of PF `(5.8)`.

The formal pieces before and after this package are now isolated: the active
route has the PF `(9.8)` characters, the PF `(9.11)` source data, membership
of `lam` in the initial degree subfamily, and the PF `(11.9)(a)` column-sum
pairing. What remains from the text is to choose the coherent extension `τ₂`
and non-base column `k`, prove the PF `(5.8)` signed image of `muQu`, and prove
the source orthogonality. The displayed signed-column formula and integer
scalar product with `lam^τ₂` are formal consequences. -/
private theorem theorem_11_9_case_a_pf58_formula_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (Uprime : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (lam : Section1.ClassFunction M)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          transformedIrreducibleFamily R σ →
            Uprime = C →
              H0 = ⊥ →
                q = Nat.card W1 →
                  Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                    SH0 →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ C) SH0C →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ Uprime) SH0U →
                    Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                      SH0 SH0C SH0U →
                      Section9.theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C C
                        SH0C →
                      lam ∈ SH0U →
                        Section1.IsIrreducibleCharacterOnGroup lam →
                          Section1.degree lam = ((q * a : ℕ) : ℂ) →
                            ∃ τ₂ :
                                Section1.ClassFunction M →ₗ[ℂ]
                                  Section1.ClassFunction G,
                              ∃ muJ : Section1.ClassFunction M,
                                ∃ k : J, k ≠ j0 ∧
                                        ∃ ε z : ℤ,
                                          (ε = 1 ∨ ε = -1) ∧
                                            Section1.scalarProduct G
                                              (τ (Section10.muColumn μ j0 - ζ))
                                              (τ (muJ -
                                                (((u / a : ℕ) : ℂ) • lam))) = 0 ∧
                                            τ (muJ -
                                                (((u / a : ℕ) : ℂ) • lam)) =
                                              (ε : ℂ) •
                                                Section4Scratch.omegaColumnSigma σ ω k -
                                                  (((u / a : ℕ) : ℂ) • τ₂ lam) ∧
                                            Section1.scalarProduct G
                                              (τ (Section10.muColumn μ j0 - ζ))
                                              (τ₂ lam) = (z : ℂ) := by
  intro _h11 _hNotation _hSHC _hζ _hR _hUprimeC _hH0bot _hqW1 _hcaseA _hSH0
    _hSH0C _hSH0U _hchar _hPF911source
    _hlamSH0U _hlamIrr _hlamDegree
  have hlamSH0C :
      lam ∈ SH0C :=
    theorem_11_9_case_a_mem_SH0C_of_mem_SH0U
      M MF H0 C Uprime SH0C SH0U lam _hUprimeC _hSH0C _hSH0U _hlamSH0U
  have hζIrr :
      Section1.IsIrreducibleCharacterOnGroup ζ :=
    theorem_11_9_SHC_irreducible_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      _h11 _hNotation _hSHC _hζ
  have hζDegree :
      Section1.degree ζ = (Nat.card W1 : ℂ) :=
    theorem_11_9_SHC_degree_eq_card_W1_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ ζ p q _h11 _hSHC _hζ
  have hqgt : q > p :=
    theorem_11_9_q_gt_p_of_theorem_11_8
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      _h11 _hNotation _hSHC _hζ _hR hζIrr hζDegree
  have hdegreeDvd : a ∣ q * u :=
    theorem_11_9_case_a_degree_dvd_of_characterData
      M MF U C H0 Uprime W1 W2 SH0 SH0C SH0U p q a u _hcaseA _hchar
  have hdiv : a ∣ u :=
    theorem_11_9_case_a_parameter_dvd_quotient_of_degree_dvd
      M MF U C H0 W1 W2 p q a u _hcaseA hqgt hdegreeDvd
  rcases theorem_11_9_case_a_pf58_extension_inputs_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ Uprime
      SH0 SH0C SH0U lam p q a u _h11 _hNotation _hSHC _hζ _hR _hUprimeC
      _hH0bot _hqW1 _hcaseA _hSH0 _hSH0C _hSH0U _hchar _hPF911source
      _hlamSH0U _hlamIrr _hlamDegree with
    ⟨τ₂, hExt, muJ, hmuJSH0C, hmuJDegree, _hmuJLinear, k, hk, ε, hε, horth,
      hmuJSigned⟩
  have hdegreeRatio :
      Section1.degree muJ =
        (((u / a : ℕ) : ℂ) * Section1.degree lam) :=
    theorem_11_9_case_a_degree_muQu_eq_ratio_lambda_of_dvd
      M lam muJ q a u hdiv _hlamDegree hmuJDegree
  have hψVirt :
      Theory.Character.IsVirtualCharacter (τ (Section10.muColumn μ j0 - ζ)) :=
    theorem_11_9_tau_muColumn_sub_SHC_virtual_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC i0 j0 μ δSign ω σ τ ζ p q
      _h11 _hNotation _hSHC _hζ
  have hτ₂lamVirt : Theory.Character.IsVirtualCharacter (τ₂ lam) :=
    hExt.2.1 lam (Section5.integerSpan_of_mem SH0C hlamSH0C)
  rcases Section2.scalarProduct_isVirtualCharacter_eq_int hψVirt hτ₂lamVirt with
    ⟨z, hz⟩
  have hagreeCombo :
      τ₂ (muJ - (((u / a : ℕ) : ℂ) • lam)) =
        τ (muJ - (((u / a : ℕ) : ℂ) • lam)) :=
    theorem_11_9_agrees_on_sub_nat_smul_of_degree
      M SH0C τ τ₂ muJ lam (u / a) hmuJSH0C hlamSH0C hdegreeRatio hExt.2.2
  exact ⟨τ₂, muJ, k, hk, ε, z, hε, horth,
    theorem_11_9_case_a_pf58_formula_of_extension_value
      M W ω σ τ τ₂ lam muJ k u a ε hagreeCombo hmuJSigned,
    hz⟩

/-- Remaining PF `(11.9)(c)` source computation after the formal reductions
have supplied the PF `(9.11)` case-a source data and the two PF `(9.8)`
characters used in the displayed scalar-product calculation. The textbook step
uses the coherent extension from `(9.11)` and `(5.8)`. -/
private theorem theorem_11_9_case_a_scalar_product_equation_of_pf911_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (Uprime : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (lam : Section1.ClassFunction M)
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
      section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          transformedIrreducibleFamily R σ →
            Uprime = C →
              H0 = ⊥ →
                q = Nat.card W1 →
                  Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                    SH0 →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ C) SH0C →
                  Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                    (H0 ⊔ Uprime) SH0U →
                    Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                      SH0 SH0C SH0U →
                      Section9.theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C C
                        SH0C →
                      lam ∈ SH0U →
                        Section1.IsIrreducibleCharacterOnGroup lam →
                          Section1.degree lam = ((q * a : ℕ) : ℂ) →
                            ∃ ε z : ℤ,
                              (ε = 1 ∨ ε = -1) ∧
                                ((0 : ℂ) =
                                  (ε : ℂ) - (((u / a : ℕ) : ℂ) * (z : ℂ))) := by
  intro _h11 _hNotation _hSHC _hζ _hR _hUprimeC _hH0bot _hqW1 _hcaseA _hSH0
    _hSH0C _hSH0U _hchar _hPF911source
    _hlamSH0U _hlamIrr _hlamDegree
  have _hlamDegreeSubfamily :
      lam ∈ Section9.degreeSubfamily_sec9 M SH0C (Nat.card W1 * a) :=
    theorem_11_9_case_a_lambda_mem_degreeSubfamily_of_kernel_families
      M MF H0 C Uprime W1 SH0C SH0U lam q a _hUprimeC _hqW1 _hSH0C _hSH0U
      _hlamSH0U _hlamDegree
  have _hpsiOmegaColumn :
      ∀ k : J,
        Section1.scalarProduct G
          (τ (Section10.muColumn μ j0 - ζ))
          (Section4Scratch.omegaColumnSigma σ ω k) = 1 := by
    intro k
    exact
      theorem_11_9_tau_muColumn_sub_SHC_omegaColumnSigma_scalarProduct_of_hypothesis
        M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 k μ δSign ω σ τ ζ p q
        _h11 _hNotation _hSHC _hζ _hR
  rcases theorem_11_9_case_a_pf58_formula_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ Uprime
      SH0 SH0C SH0U lam p q a u _h11 _hNotation _hSHC _hζ _hR _hUprimeC
      _hH0bot _hqW1 _hcaseA _hSH0 _hSH0C _hSH0U _hchar _hPF911source
      _hlamSH0U _hlamIrr _hlamDegree with
    ⟨τ₂, muJ, k, _hk, ε, z, hε, horth, hformula, hz⟩
  exact ⟨ε, z, hε,
    theorem_11_9_case_a_scalar_product_equation_of_pf58_formula
      M (τ (Section10.muColumn μ j0 - ζ)) W ω σ τ τ₂ lam muJ k u a ε z
      hε horth hformula (_hpsiOmegaColumn k) hz⟩

/-- Remaining scalar-product source computation in PF `(11.9)(c)` once PF
`(9.8)` has supplied the case-a character data. The text uses the coherent
extension from PF `(9.11)` and PF `(5.8)` to obtain the displayed equation. -/
private theorem theorem_11_9_case_a_scalar_product_equation_of_characterData_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (Uprime : Subgroup G)
    (SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
    (p q a u : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
              Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                Uprime = (_root_.commutator U).map U.subtype →
                Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                  SH0 →
                Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                  (H0 ⊔ C) SH0C →
                Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                  (H0 ⊔ Uprime) SH0U →
                Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                  SH0 SH0C SH0U →
                  ∃ ε z : ℤ,
                    (ε = 1 ∨ ε = -1) ∧
                      ((0 : ℂ) =
                        (ε : ℂ) -
                          (((u / a : ℕ) : ℂ) * (z : ℂ))) := by
  intro h11 _hNotation _hSHC _hζ _hR hcaseA _hpairing hUprime hSH0 hSH0C hSH0U hchar
  have hUprimeC : Uprime = C :=
    theorem_11_9_case_a_Uprime_eq_C_of_hypothesis
      M MF H U C H0 W1 W2 Uprime S τ p q h11 hUprime
  have hH0bot : H0 = ⊥ :=
    (theorem_11_7 M MF H U C H0 W1 W2 S τ p q h11).2.2
  have hqW1 : q = Nat.card W1 := by
    rcases h11 with
      ⟨_h10, _hHMF, _htype, _hHleD, _hUleD, _hCeq, _hH0H, _hH0normM,
        _hp, _hquot, _hchief, _hcomm, _hpW2, hqW1, _hPDef, _hOddAnd92⟩
    exact hqW1
  rcases theorem_11_9_case_a_natCardW1_data_of_hypothesis
      M MF H U C H0 W1 W2 Uprime S SH0 SH0C SH0U τ p q a u h11 hcaseA
      hchar with
    ⟨_hcaseA_W1, _hchar_W1⟩
  have _hPF911source :
      Section9.theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C C SH0C :=
    theorem_11_9_case_a_pf911_sourceData_of_characterData
      M MF H U C H0 W1 W2 Uprime S SH0 SH0C SH0U τ p q a u h11 hcaseA hUprime
      hSH0 hSH0C hSH0U hchar
  rcases theorem_11_9_case_a_degree_qa_character_of_characterData
      M MF U C H0 Uprime W1 W2 SH0 SH0C SH0U p q a u hUprime hcaseA hchar with
    ⟨lam, hlamSH0U, hlamIrr, hlamDegree⟩
  exact theorem_11_9_case_a_scalar_product_equation_of_pf911_source
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ Uprime
    SH0 SH0C SH0U lam p q a u h11 _hNotation _hSHC _hζ _hR hUprimeC
    hH0bot hqW1 hcaseA hSH0 hSH0C hSH0U hchar _hPF911source hlamSH0U hlamIrr
    hlamDegree

/-- Remaining scalar-product source computation in PF `(11.9)(c)`: after the
formal base PF9 kernel family is available, Lean constructs the PF `(9.8)`
character data and leaves only the displayed source equation. -/
private theorem theorem_11_9_case_a_scalar_product_equation_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
              Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  ∃ ε z : ℤ,
                    (ε = 1 ∨ ε = -1) ∧
                      ((0 : ℂ) =
                        (ε : ℂ) -
                          ((((Nat.card U / Nat.card C) / a : ℕ) : ℂ) *
                            (z : ℂ))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_base_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨SH0, hSH0⟩
  rcases theorem_11_9_case_a_kernel_subfamilies_of_base
      M MF H U C H0 W1 W2 S τ p q SH0 h11 hSH0 with
    ⟨Uprime, SH0C, SH0U, hUprime, hSH0C, hSH0U⟩
  rcases theorem_11_9_case_a_characterData_of_kernel_bridges
      M MF H U C H0 W1 W2 S τ Uprime SH0 SH0C SH0U p q a
      h11 hcaseA hUprime hSH0 hSH0C hSH0U with
    ⟨u, hu, hchar⟩
  rcases theorem_11_9_case_a_scalar_product_equation_of_characterData_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ Uprime
      SH0 SH0C SH0U p q a u h11 hNotation hSHC hζ hR hcaseA hpairing hUprime
      hSH0 hSH0C hSH0U hchar with
    ⟨ε, z, hε, hscalar⟩
  refine ⟨ε, z, hε, ?_⟩
  simpa [hu] using hscalar

/-- Remaining source core for PF `(11.9)(c)` after the formal subfamily
extraction: the base PF9 kernel family is now a formal filtered family, while
the displayed scalar-product equation remains the source computation. -/
private theorem theorem_11_9_case_a_base_kernel_scalar_product_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  ∃ SH0 : Finset (Section1.ClassFunction M),
                    Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                      SH0 ∧
                    ∃ ε z : ℤ,
                      (ε = 1 ∨ ε = -1) ∧
                        ((0 : ℂ) =
                          (ε : ℂ) -
                            ((((Nat.card U / Nat.card C) / a : ℕ) : ℂ) *
                              (z : ℂ))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_base_kernel_family_of_hypothesis
      M MF H U C H0 W1 W2 S τ p q h11 with
    ⟨SH0, hSH0⟩
  rcases theorem_11_9_case_a_scalar_product_equation_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨ε, z, hε, hscalar⟩
  exact ⟨SH0, hSH0, ε, z, hε, hscalar⟩

/-- Repackage the narrowed PF `(11.9)(c)` source core into the full PF `(9.8)`
kernel-family/scalar-product output. The larger kernel families are formal
filtered subfamilies of the base kernel family. -/
private theorem theorem_11_9_case_a_scalar_product_kernel_source_core
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
              Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  ∃ Uprime : Subgroup G,
                    ∃ SH0 SH0C SH0U : Finset (Section1.ClassFunction M),
                      Uprime = (_root_.commutator U).map U.subtype ∧
                        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF H0
                          SH0 ∧
                        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                          (H0 ⊔ C) SH0C ∧
                        Section9.kernelInducedFamily M (ambientDerivedSubgroup M) MF
                          (H0 ⊔ Uprime) SH0U ∧
                        ∃ ε z : ℤ,
                          (ε = 1 ∨ ε = -1) ∧
                            ((0 : ℂ) =
                              (ε : ℂ) -
                                ((((Nat.card U / Nat.card C) / a : ℕ) : ℂ) *
                                  (z : ℂ))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_base_kernel_scalar_product_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨SH0, hSH0, hscalar⟩
  rcases theorem_11_9_case_a_kernel_subfamilies_of_base
      M MF H U C H0 W1 W2 S τ p q SH0 h11 hSH0 with
    ⟨Uprime, SH0C, SH0U, hUprime, hSH0C, hSH0U⟩
  exact ⟨Uprime, SH0, SH0C, SH0U, hUprime, hSH0, hSH0C, hSH0U, hscalar⟩

/-- Source character/scalar-product core for PF `(11.9)(c)`.

This isolates the remaining textbook work after the formal arithmetic and
PF `(9.8)` degree-divisibility extraction: PF `(9.8)` supplies the case-a
character data, PF `(9.11)` supplies the coherent extension on
`S(C)-S(HC)`, and PF `(5.8)` supplies the displayed scalar-product equation.
The quotient-cardinality normalization is formalized in the wrapper below. -/
private theorem theorem_11_9_case_a_scalar_product_character_source_core
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  ∃ u : ℕ, ∃ Uprime : Subgroup G,
                    ∃ SH0 SH0C SH0U : Finset (Section1.ClassFunction M),
                      Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                        SH0 SH0C SH0U ∧
                        ∃ ε z : ℤ,
                          (ε = 1 ∨ ε = -1) ∧
                            ((0 : ℂ) =
                              (ε : ℂ) - ((((u / a : ℕ) : ℂ) * (z : ℂ)))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_scalar_product_kernel_source_core
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨Uprime, SH0, SH0C, SH0U, hUprime, hSH0, hSH0C, hSH0U, hscalar⟩
  rcases theorem_11_9_case_a_characterData_of_kernel_bridges
      M MF H U C H0 W1 W2 S τ Uprime SH0 SH0C SH0U p q a
      h11 hcaseA hUprime hSH0 hSH0C hSH0U with
    ⟨u, hu, hchar⟩
  have hscalar' :
      ∃ ε z : ℤ,
        (ε = 1 ∨ ε = -1) ∧
          ((0 : ℂ) =
            (ε : ℂ) - ((((u / a : ℕ) : ℂ) * (z : ℂ)))) := by
    simpa [hu] using hscalar
  exact ⟨u, Uprime, SH0, SH0C, SH0U, hchar, hscalar'⟩

/-- Source character/scalar-product package for PF `(11.9)(c)`, with the
quotient-cardinality parameter normalized to `|U/C|`. -/
private theorem theorem_11_9_case_a_scalar_product_character_source_data
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  ∃ u : ℕ, ∃ Uprime : Subgroup G,
                    ∃ SH0 SH0C SH0U : Finset (Section1.ClassFunction M),
                      u = Nat.card U / Nat.card C ∧
                        Section9.case_9_7_a_characterData M MF U H0 C Uprime p q a u
                          SH0 SH0C SH0U ∧
                        ∃ ε z : ℤ,
                          (ε = 1 ∨ ε = -1) ∧
                            ((0 : ℂ) =
                              (ε : ℂ) - ((((u / a : ℕ) : ℂ) * (z : ℂ)))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_scalar_product_character_source_core
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨u, Uprime, SH0, SH0C, SH0U, hchar, hscalar⟩
  have hu : u = Nat.card U / Nat.card C := by
    rcases hchar with
      ⟨_hdegreeDiv, _hunderlyingDiv, hBarU, _hreducible, _hlinHC, _hSH0U⟩
    exact theorem_11_quotientBarUCardinality_eq_card_div U C u hBarU
  exact ⟨u, Uprime, SH0, SH0C, SH0U, hu, hchar, hscalar⟩

/-- Source scalar-product equation in PF `(11.9)(c)`, in the degree-divisibility
form provided by PF `(9.8)`.

This is the displayed calculation
`0 = ±1 - (u/a) * (χ, λ^{τ₂})` from the textbook proof, with the second factor
recorded by an integer witness. The divisibility is recorded as
`a ∣ q * |U/C|`, matching the character-degree output before the formal
coprimality step removes the factor `q`. -/
private theorem theorem_11_9_case_a_parameter_scalar_product_degree_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  a ∣ q * (Nat.card U / Nat.card C) ∧
                    ∃ ε z : ℤ,
                      (ε = 1 ∨ ε = -1) ∧
                        ((0 : ℂ) =
                          (ε : ℂ) -
                            ((((Nat.card U / Nat.card C) / a : ℕ) : ℂ) *
                              (z : ℂ))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_scalar_product_character_source_data
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨u, Uprime, SH0, SH0C, SH0U, hu, hchar, hscalar⟩
  have hdegree_u : a ∣ q * u :=
    theorem_11_9_case_a_degree_dvd_of_characterData
      M MF U C H0 Uprime W1 W2 SH0 SH0C SH0U p q a u hcaseA hchar
  have hdegree : a ∣ q * (Nat.card U / Nat.card C) := by
    simpa [hu] using hdegree_u
  have hscalar' :
      ∃ ε z : ℤ,
        (ε = 1 ∨ ε = -1) ∧
          ((0 : ℂ) =
            (ε : ℂ) -
              ((((Nat.card U / Nat.card C) / a : ℕ) : ℂ) * (z : ℂ))) := by
    simpa [hu] using hscalar
  exact ⟨hdegree, hscalar'⟩

/-- Source scalar-product equation in PF `(11.9)(c)`, before the arithmetic
conversion to an integer unit equation.

The source computation gives the degree-divisibility form
`a ∣ q * |U/C|` plus the displayed equation. The formal PF `(11.9)(b)`
inequality `q > p` and case `(9.7.a)` arithmetic then remove the factor `q`. -/
private theorem theorem_11_9_case_a_parameter_scalar_product_equation_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  a ∣ Nat.card U / Nat.card C ∧
                    ∃ ε z : ℤ,
                      (ε = 1 ∨ ε = -1) ∧
                        ((0 : ℂ) =
                          (ε : ℂ) -
                            ((((Nat.card U / Nat.card C) / a : ℕ) : ℂ) *
                              (z : ℂ))) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_parameter_scalar_product_degree_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨hdegreeDvd, heq⟩
  have hqgt : q > p :=
    theorem_11_9_q_gt_p_after_character_bridge
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  exact ⟨theorem_11_9_case_a_parameter_dvd_quotient_of_degree_dvd
    M MF U C H0 W1 W2 p q a (Nat.card U / Nat.card C) hcaseA hqgt
    hdegreeDvd, heq⟩

/-- Source scalar-product equation in PF `(11.9)(c)`.

The textbook computation gives
`0 = ±1 - (u/a) * (χ, λ^{τ₂})`, with both factors integral. This source
package records the resulting divisibility of `u = |U/C|` by the case-a
parameter and the unit equation for the integer ratio. -/
private theorem theorem_11_9_case_a_parameter_scalar_unit_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  a ∣ Nat.card U / Nat.card C ∧
                    ∃ ε z : ℤ,
                      (ε = 1 ∨ ε = -1) ∧
                        ((((Nat.card U / Nat.card C) / a : ℕ) : ℤ) * z = ε) := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_parameter_scalar_product_equation_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨hdiv, heq⟩
  exact ⟨hdiv,
    theorem_11_9_case_a_scalar_unit_equation_of_complex_source
      a (Nat.card U / Nat.card C) heq⟩

/-- Source scalar-product output in PF `(11.9)(c)`.

The textbook gets this from `(9.8.d)`, `(9.8.b)`, `(9.11)`, and `(5.8)`: for
case `(9.7.a)`, the scalar-product equation forces the integer ratio
`(|U/C|) / a` to be `1`. -/
private theorem theorem_11_9_case_a_parameter_divisor_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  a ∣ Nat.card U / Nat.card C ∧
                    (Nat.card U / Nat.card C) / a = 1 := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_parameter_scalar_unit_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨hdiv, hunit⟩
  exact ⟨hdiv,
    theorem_11_9_case_a_ratio_eq_one_of_scalar_unit_equation
      a (Nat.card U / Nat.card C) hdiv hunit⟩

/-- The scalar-product source computation in PF `(11.9)(c)` identifying the
case `(9.7.a)` parameter with the quotient cardinality `|U/C|`. -/
private theorem theorem_11_9_case_a_parameter_eq_quotient_of_scalar_source
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q a : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                  a = Nat.card U / Nat.card C := by
  intro h11 hNotation hSHC hζ hR hcaseA hpairing
  rcases theorem_11_9_case_a_parameter_divisor_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing with
    ⟨hdiv, hratio⟩
  exact theorem_11_9_case_a_parameter_eq_quotient_of_div_eq_one
    a (Nat.card U / Nat.card C) hdiv hratio

/-- Remaining source outputs for public `(11.9)`.

The row-orthogonality output is the computation in `(11.9)(a)`, stated in the
PF10 sigma-irreducible form. The parameter equality is the scalar-product
calculation in `(11.9)(c)` showing that a case `(9.7.a)` parameter is the
quotient cardinality `|U/C|`. -/
private theorem theorem_11_9_source_outputs_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
          ζ ∈ SHC →
            transformedIrreducibleFamily R σ →
              Section10.orthogonalToSigmaIrreducibles W σ
                (τ (Section10.muColumn μ j0 - ζ) -
                  Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
              ∀ a : ℕ,
                Section9.case_9_7_a_data M MF U W1 W2 H0 C p q a →
                  Section9.case_9_7_a_pairingVanishingData MF U H0 q →
                    a = Nat.card U / Nat.card C := by
  intro h11 hNotation hSHC hζ hR
  refine ⟨?_, ?_⟩
  · exact theorem_11_9_sigma_row_orthogonality_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR
  · intro a hcaseA hpairing
    exact theorem_11_9_case_a_parameter_eq_quotient_of_scalar_source
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q a
      h11 hNotation hSHC hζ hR hcaseA hpairing

/-- Proof of `theorem_11_9_statement` reduced to the named source outputs. -/
public theorem theorem_11_9
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {I J : Type*}
    [Fintype I]
    [Fintype J]
    [DecidableEq I]
    [DecidableEq J]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (W : Subgroup M)
    (A A0 : Set M)
    (S SHC : Finset (Section1.ClassFunction M))
    (R : Finset (Section1.ClassFunction G))
    (i0 : I)
    (j0 : J)
    (μ : I → J → Section1.ClassFunction M)
    (δSign : J → ℤ)
    (ω : I → J → Section1.ClassFunction W)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G)
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ζ : Section1.ClassFunction M)
    (p q : ℕ)
    : hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      Section10.section10FourSixNotationSupportedData M W1 W2 W A A0 i0 j0 μ δSign ω σ τ →
        section11Subfamily (H ⊔ C) S SHC →
        ζ ∈ SHC →
          transformedIrreducibleFamily R σ →
          Section5.orthogonalToFinset R
            (τ (Section10.muColumn μ j0 - ζ) -
              Finset.sum Finset.univ (fun j : J => σ (ω i0 j))) ∧
          q > p ∧
          (∃ u : ℕ,
            u = Nat.card U / Nat.card C ∧
              case_9_7_b_for_section11 M MF U W1 W2 H0 C p q u) ∧
          section16TypeIII M MF := by
  intro h11 hNotation hSHC hζ hR
  rcases theorem_11_9_source_outputs_of_hypothesis
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR with
    ⟨hrowSigma, hparameter_eq⟩
  exact theorem_11_9_outputs_of_source_data_after_quotient_arithmetic_bridge
    M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
    (fun _h11' _hNotation' _hSHC' _hζ' => hrowSigma)
    (fun _h11' => hparameter_eq)
    h11 hNotation hSHC hζ hR

public theorem theorem_11_exists_transformedIrreducibleFamily
    {G : Type u} [Group G] [Finite G]
    {M : Subgroup G}
    (W : Subgroup M)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G) :
    ∃ R : Finset (Section1.ClassFunction G),
      transformedIrreducibleFamily R σ := by
  classical
  rcases Theory.Character.exists_completeIrreducibleCharacterFamily_sum_degree_normSq
      (G := W) with
    ⟨ι, hι, χrep, hχrep, _hsum⟩
  let : Fintype ι := hι
  let : DecidableEq ι := Classical.decEq ι
  let χ : ι → Section1.ClassFunction W :=
    fun i => Section1.ofConjClassFunction (χrep i)
  have hχirr : ∀ i, Section1.IsIrreducibleCharacterOnGroup (χ i) := by
    intro i
    exact Section3.ofConjClassFunction_isIrreducibleCharacterOnGroup
      (hχrep.1 i)
  have hχcomplete : ∀ θ : Section1.ClassFunction W,
      Section1.IsIrreducibleCharacterOnGroup θ → ∃ i, χ i = θ := by
    intro θ hθirr
    let θrep : Theory.Character.ConjClassFunction W :=
      Section1.toConjClassFunction θ
        (Section3.isClassFunction_of_irreducibleCharacterOnGroup hθirr)
    have hθrepirr : Theory.Character.IsIrreducibleConjCharacter θrep :=
      Section6.theorem_6_6_toConjClassFunction_irreducible hθirr
    rcases hχrep.2.1 θrep hθrepirr with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    ext w
    change χrep i (ConjClasses.mk w) = θ w
    rw [hi]
    rfl
  refine ⟨Finset.univ.image (fun i => σ (χ i)), ?_⟩
  intro ψ
  constructor
  · intro hψ
    rcases Finset.mem_image.mp hψ with ⟨i, _hi, rfl⟩
    exact ⟨χ i, hχirr i, rfl⟩
  · rintro ⟨ω, hωirr, rfl⟩
    rcases hχcomplete ω hωirr with ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [hi]⟩

/-- Hypothesis `(11.2)` forces its selected Type-P complement to be cyclic.
This is the cyclic-complement consequence of PF `(11.9)`, case `(9.7.b)`,
and PF `(11.6)` used in the Type-III/IV branch of PF `(12.10)`. -/
public theorem theorem_11_complement_isCyclic_of_hypothesis
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    (M MF H U C H0 W1 W2 : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (τ : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (p q : ℕ) :
    hypothesis_11_2_data M MF H U C H0 W1 W2 S τ p q →
      IsCyclic U := by
  classical
  intro h11
  have h10 :
      Section10.hypothesis_10_1_supported_data M MF W1 W2 (section16HatW W1 W2) S τ :=
    h11.1
  rcases Section10.exists_section10FourSixNotationSupportedData_of_hypothesis_10_1_supported_data h10 with
    ⟨I, instI, decI, J, instJ, decJ, W, A, A0, i0, j0, μ, δSign,
      ω, σ, hNotation⟩
  let : Fintype I := instI
  let : DecidableEq I := decI
  let : Fintype J := instJ
  let : DecidableEq J := decJ
  let SHC : Finset (Section1.ClassFunction M) :=
    S.filter fun χ =>
      Section1.subgroupInKernel' χ ((H ⊔ C).subgroupOf M)
  have hHCle : H ⊔ C ≤ M :=
    sup_le
      (theorem_11_3_H_le_M_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11)
      (theorem_11_3_C_le_M_of_hypothesis
        M MF H U C H0 W1 W2 S τ p q h11)
  have hSHC : section11Subfamily (H ⊔ C) S SHC := by
    refine ⟨hHCle, ?_⟩
    intro χ
    simp [SHC]
  rcases section11Subfamily_H_sup_C_nonempty_of_hypothesis
      M MF H U C H0 W1 W2 S SHC τ p q h11 hSHC with
    ⟨ζ, hζ⟩
  rcases theorem_11_exists_transformedIrreducibleFamily W σ with
    ⟨R, hR⟩
  rcases theorem_11_9
      M MF H U C H0 W1 W2 W A A0 S SHC R i0 j0 μ δSign ω σ τ ζ p q
      h11 hNotation hSHC hζ hR with
    ⟨_hOrth, _hqgt, ⟨u, _hu, hcaseB⟩, _hTypeIII⟩
  exact theorem_11_9_complement_isCyclic_of_case_b
    M MF H U C H0 W1 W2 S τ p q u h11 hcaseB

/-- The Type-III/IV complement selected by Definition (8.4) is cyclic.

This packages the source route used in PF (12.10): PF (9.4) selects
H0 and its prime, PF (10.1) supplies the supported Dade package, and
PF (11.9) gives the cyclic-complement conclusion. -/
public theorem theorem_11_complement_isCyclic_of_typeP_typeIIIIV
    {G : Type u}
    [Group G]
    [Finite G]
    [IsMinCE G]
    {M MF U W1 W2 : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hMF : section16MFSubgroup M MF)
    (hP : Section8.typePDefinitionData M MF U W1 W2)
    (hCond : Section8.typeIIToIVSourceCondition M U W1)
    (hLate : section16TypeIII M MF ∨ section16TypeIV M MF) :
    IsCyclic U := by
  classical
  have h92 :
      Section9.hypothesis_9_2_statement
        M MF U W1 W2 (Nat.card W1) :=
    theorem_11_hypothesis_9_2_of_typeP_typeIIIIV
      (G := G) hM hMF hP hCond hLate
  rcases Section9.theorem_9_4_source_core_sec9 M MF U W1 W2 (Nat.card W1) h92 with
    ⟨H0, hp, hho⟩
  rcases hho with
    ⟨hH0MF, hMFM, hH0NormalM, _hH0NormalMF, hH0LtMF, hElem, hTypeData⟩
  rcases hTypeData hLate with ⟨hW2card, hChief, hNotCent⟩
  have hW2prime : Nat.Prime (Nat.card W2) := by
    rw [hW2card]
    exact hp.property
  rcases theorem_11_exists_hypothesis_10_1_supported_of_typeP_typeIIIIV
      (G := G) hM hMF hP hCond hLate hW2prime with
    ⟨S, τ, h10⟩
  have hP' := hP
  rcases hP' with
    ⟨_hMF, _hW1cyc, _hW1ne, _hW1Hall, _hMcomp, hUleD, _hUnil,
      _hW1norm, hDerComp, _hMFnoncyc, _hSecond, _hFit, _hFitLe,
      _hW2le, _hW2cyc, _hW2ne, _hCent, _hNorm⟩
  have hMFleD : MF ≤ ambientDerivedSubgroup M := hDerComp.1
  have hH0M : H0 ≤ M := hH0MF.trans hMFM
  have hNormalIn : section10NormalIn H0 M :=
    ⟨hH0M, hH0NormalM⟩
  rcases hElem with ⟨hH0NormalMF, hElemAbelian⟩
  have hQuot :
      ∃ hH0H : (H0.subgroupOf MF).Normal,
        letI : (H0.subgroupOf MF).Normal := hH0H
        Nontrivial (MF ⧸ H0.subgroupOf MF) ∧
          IsElementaryAbelian hp.val (MF ⧸ H0.subgroupOf MF) := by
    refine ⟨hH0NormalMF, ?_⟩
    let : (H0.subgroupOf MF).Normal := hH0NormalMF
    constructor
    · have hH0neTop : H0.subgroupOf MF ≠ ⊤ := by
        intro htop
        have hMFleH0 : MF ≤ H0 := (Subgroup.subgroupOf_eq_top).1 htop
        exact hH0LtMF.not_ge hMFleH0
      exact (QuotientGroup.nontrivial_iff
        (N := H0.subgroupOf MF)).2 hH0neTop
    · exact hElemAbelian
  have hComm : ¬ ⁅U, MF⁆ ≤ H0 := by
    intro hle
    exact hNotCent
      ((Section9.quotientCentralizedBy_iff_commutator_le_sec9).2 hle)
  have hOddM : Odd (Nat.card M) :=
    Odd.of_dvd_nat IsMinCE.odd_order
      (Subgroup.card_subgroup_dvd_card M)
  let C : Subgroup G := subgroupCentralizerIn U MF
  have h11 :
      hypothesis_11_2_data
        M MF MF U C H0 W1 W2 S τ hp.val (Nat.card W1) :=
    ⟨h10, rfl, hLate, hMFleD, hUleD, rfl, hH0MF, hNormalIn,
      hp.property, hQuot, hChief, hComm, hW2card.symm, rfl, hP, hOddM, h92⟩
  exact theorem_11_complement_isCyclic_of_hypothesis
    M MF MF U C H0 W1 W2 S τ hp.val (Nat.card W1) h11


end CFSG.Section11
