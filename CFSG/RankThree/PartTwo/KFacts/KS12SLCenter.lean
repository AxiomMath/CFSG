module

public import CFSG.RankThree.PartTwo.Sec4.LThreePiDefs
public import CFSG.RankThree.PartTwo.Sec4.Vocabulary
import CFSG.LieType.Universal.Unitary.Clause0
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.Shared.Adapters.ProjectiveSpecialLinear_2
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartTwo.KFacts

open CFSG CFSG.Assembly.LowTwoRank Matrix

theorem center_statedSU_three_eq_bot {K : Type} [Field K] {p f : ℕ} [hp : Fact p.Prime]
    (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2) (hq : p ^ f % 3 = 1) :
    Subgroup.center (StatedSU 3 (p ^ f) K) = ⊥ := by
  have hu : CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p f K :=
    ⟨hp.out, hf, by rw [hK, ← pow_mul, mul_comm]⟩
  have := hu.finite
  have hnq : ((3 : ℕ), p ^ f) ≠ (3, 2) := fun h => by
    have h2 := congrArg Prod.snd h
    simp only at h2
    omega
  have hZ := (CFSG.LieType.Universal.Unitary.isQuasisimple_statedSU_of_card hK le_rfl hnq).2
  rw [eq_bot_iff, hZ]
  intro z hz
  rw [Subgroup.mem_subgroupOf] at hz
  obtain ⟨ζ, hζ⟩ := hz
  have hmem : (z : GL (Fin 3) K) ∈ Sec4.slPi false 3 (p ^ f) K := z.2
  rw [Sec4.mem_slPi_false hu, ← hζ, GeneralLinearGroup.coe_scalar] at hmem
  obtain ⟨hdet, hunit⟩ := hmem
  simp only [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_three] at hdet
  have hdet' : (ζ : K) ^ 3 = 1 := by rw [← hdet]; ring
  have h00 := congrFun (congrFun hunit 0) 0
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    hu.bar_apply] at h00
  have hq1 : p ^ f + 1 = 3 * (p ^ f / 3) + 2 := by omega
  have h3 : (ζ : K) ^ (p ^ f + 1) = 1 := by rw [pow_succ]; exact h00
  rw [hq1, pow_add, pow_mul, hdet', one_pow, one_mul] at h3
  have hζ1 : (ζ : K) = 1 := by
    have h' : (ζ : K) ^ 3 = (ζ : K) * (ζ : K) ^ 2 := by ring
    rw [hdet', h3, mul_one] at h'
    exact h'.symm
  have hz1 : z = 1 := by
    apply Subtype.ext
    rw [← hζ, show ζ = 1 from Units.ext hζ1, map_one]
    rfl
  rw [hz1]
  exact Subgroup.one_mem _

theorem isSLThreePiAt_of_isSLThreeEpsAt {X : Type} [Group X] {p e : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (hX : Sec4.IsSLThreeEpsAt X (p ^ e)) (hq : p ^ e % 3 = 1 ∨ p ^ e % 3 = 2)
    (hZ : Subgroup.center X ≠ ⊥) : Sec4.IsSLThreePiAt X (p ^ e) := by
  obtain ⟨K, _, _, ⟨hK, ⟨φ⟩⟩ | ⟨hK, ⟨φ⟩⟩⟩ := hX
  · rcases hq with hq | hq
    · exact ⟨K, inferInstance, inferInstance, Or.inl ⟨hK, hq, ⟨φ⟩⟩⟩
    · exact absurd (GorensteinWalter.center_eq_bot_of_mulEquiv φ
        (center_statedSL_three_eq_bot (by rw [hK]; exact hq))) hZ
  · rcases hq with hq | hq
    · exact absurd (GorensteinWalter.center_eq_bot_of_mulEquiv φ (center_statedSU_three_eq_bot he hK hq)) hZ
    · exact ⟨K, inferInstance, inferInstance, Or.inr ⟨hK, hq, ⟨φ⟩⟩⟩

end CFSG.RankThree.PartTwo.KFacts
