module

public import CFSG.ClassicalInvolution.ModelFacts.CentralLiftE6
import CFSG.ClassicalInvolution.SmallCases.UpgradeCover
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.ComponentClassification.RankTwoOddLie

open Subgroup CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic CFSG.Assembly.LowTwoRank
  CFSG.Blueprint
open scoped MatrixGroups commutatorElement

theorem isFundTag_of_admissible {t : StatedLieTag} {n p f : ℕ} (hadm : StatedLieAdmissible t n p f)
    (hp2 : p ≠ 2) (hG : t ≠ .twistedG2) : IsFundTag t := by
  cases t <;> first
    | exact trivial
    | exact absurd rfl hG
    | (obtain ⟨-, -, -, h2, -⟩ := hadm; exact absurd h2 hp2)

theorem exists_surjective_of_lieModel {B : Type} [Group B] [Finite B] (hB : Open.IsQuasisimple B)
    (hZ : IsPGroup 2 (center B))
    {t : StatedLieTag} {n p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hFT : IsFundTag t)
    (hadm : StatedLieAdmissible t n p e) (hL : LieModel (B ⧸ center B) t n p e) :
    ∃ φ : (modelUniv t n p e hp).K →* B,
      Function.Surjective φ ∧ φ.ker ≤ center (modelUniv t n p e hp).K := by
  have : IsSimpleGroup (B ⧸ center B) := hB.2
  have hna := LocalAnalysis.RankThreeUC.S15.K7145Proof.quotient_center_nonabelian hB
  obtain ⟨ψ, hψs, hψk⟩ :=
    Upgrade.lieModelCentralCover t n p e hp hp2 hFT hadm (B ⧸ center B) hL
  have hker : ψ.ker = center (modelUniv t n p e hp).K := by
    refine le_antisymm hψk fun k hk => ?_
    have hc : ψ k ∈ center (B ⧸ center B) := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨g, rfl⟩ := hψs g
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hk) g]
    rw [HardMathSupport.Solomon.Coordinator.b3Lie_center_eq_bot hna, Subgroup.mem_bot] at hc
    exact hc
  obtain ⟨ψ', hψ'⟩ := ClassicalInvolution.ModelFacts.centralLift p hp2 t n e hp hFT hadm B
    (B ⧸ center B) hna (QuotientGroup.mk' _) ψ (QuotientGroup.mk'_surjective _) hψs ⟨hB.1⟩
    (by rwa [QuotientGroup.ker_mk']) (by rw [QuotientGroup.ker_mk']) hker
  refine ⟨ψ', ?_, ?_⟩
  ·
    have hdec : ∀ x : B, ∃ k, ∃ z ∈ center B, x = ψ' k * z := by
      intro x
      obtain ⟨k, hk⟩ := hψs (QuotientGroup.mk' _ x)
      have h1 : QuotientGroup.mk' (center B) (ψ' k) = QuotientGroup.mk' (center B) x := by
        rw [← hk, ← MonoidHom.comp_apply, hψ']
      refine ⟨k, (ψ' k)⁻¹ * x, ?_, by group⟩
      rw [← QuotientGroup.eq]
      exact h1
    have hle : commutator B ≤ ψ'.range := by
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      obtain ⟨k, z, hz, rfl⟩ := hdec x
      obtain ⟨k', z', hz', rfl⟩ := hdec y
      exact ⟨⁅k, k'⁆, by rw [map_commutatorElement, comm_mul_central _ _ hz hz']⟩
    intro x
    have : x ∈ ψ'.range := hle (hB.1 ▸ Subgroup.mem_top x)
    exact this
  · intro k hk
    rw [← hker, MonoidHom.mem_ker, ← hψ', MonoidHom.comp_apply, MonoidHom.mem_ker.mp hk, map_one]

theorem sl2_or_psl2_of_surjective {F : Type*} [Field F] {B : Type*} [Group B] (φ : SL(2, F) →* B)
    (hφs : Function.Surjective φ) (hφk : φ.ker ≤ center SL(2, F)) :
    Nonempty (B ≃* SL(2, F)) ∨ Nonempty (B ≃* PSL(2, F)) := by
  by_cases hk : φ.ker = ⊥
  · left
    exact ⟨(MulEquiv.ofBijective φ ⟨(MonoidHom.ker_eq_bot_iff φ).mp hk, hφs⟩).symm⟩
  · right
    have hkc : φ.ker = center SL(2, F) := by
      refine le_antisymm hφk fun x hx => ?_
      obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
      have hy1' : y ≠ 1 := fun h1 => hy1 (Subtype.ext h1)
      rcases (mem_center_sl2_iff y).mp (hφk hy) with h1 | h1
      · exact absurd h1 hy1'
      · rcases (mem_center_sl2_iff x).mp hx with h2 | h2
        · rw [h2]; exact one_mem _
        · rw [h2, ← h1]; exact hy
    exact ⟨((QuotientGroup.quotientMulEquivOfEq hkc).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφs)).symm⟩

end CFSG.ComponentClassification.RankTwoOddLie
