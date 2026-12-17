module

import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofOMinusFacts
import CFSG.LocalAnalysis.GLTheoremB.I2810.AltDegree
import CFSG.CGT.Foote82.T66.Overgroup
public import CFSG.CGT.Foote82.T66.CaseIIRefl
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofOMinusFacts
import CFSG.Shared.RankThree.PartTwo.Sec19.SimsTheoremCOmegaBridge

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.CGT.Foote82

open CFSG.Open CFSG.Quasithin.G11 CFSG.RankThree.PartTwo CFSG.PGLModel

namespace CaseII

section Dickson

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
  {Q : QuadraticForm (ZMod 2) W}

private theorem dickson_mul (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {g t : W ≃ₗ[ZMod 2] W}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q)
    (ht : t ∈ TauCeti.QuadraticMap.orthogonalGroup Q) :
    (Module.finrank (ZMod 2)
        ↥(LinearMap.range (((g * t : W ≃ₗ[ZMod 2] W) : Module.End (ZMod 2) W) - 1)) : ZMod 2) =
      Module.finrank (ZMod 2) ↥(LinearMap.range ((g : Module.End (ZMod 2) W) - 1)) +
        Module.finrank (ZMod 2) ↥(LinearMap.range ((t : Module.End (ZMod 2) W) - 1)) :=
  CFSG.RankThree.OrthogonalInvolutions.natCast_finrank_commSpace_mul hQ hg ht

private theorem mem_commutator_iff_even (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h6 : 6 ≤ Module.finrank (ZMod 2) W) {g : W ≃ₗ[ZMod 2] W}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) :
    g ∈ ⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆ ↔
      Even (Module.finrank (ZMod 2) ↥(LinearMap.range ((g : Module.End (ZMod 2) W) - 1))) := by
  rw [CFSG.RankThree.Literature.FSmith.commutator_orthogonalGroup_eq_omegaGroup hQ h6,
    CFSG.RankThree.OrthogonalInvolutions.mem_omegaGroup]
  exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩

end Dickson

private theorem cdim6_eq_toLinEquiv (g : GL (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)) :
    cdim6 g = Module.finrank (ZMod 2) ↥(LinearMap.range
      (((CFSG.ClassicalGroups.Orthogonal.toLinEquiv (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2) g) :
        Module.End (ZMod 2) (Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ZMod 2)) - 1)) := by
  have e : Matrix.mulVecLin
      ((g : Matrix (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)) - 1) =
      (((CFSG.ClassicalGroups.Orthogonal.toLinEquiv (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2) g) :
        Module.End (ZMod 2) (Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ZMod 2)) - 1) := by
    refine LinearMap.ext fun x => ?_
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, LinearMap.sub_apply,
      one_apply_eq_self, LinearEquiv.coe_toLinearMap,
      CFSG.ClassicalGroups.Orthogonal.toLinEquiv_apply]
  show Module.finrank (ZMod 2) ↥(LinearMap.range (Matrix.mulVecLin
    ((g : Matrix (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)) - 1))) = _
  rw [e]

private theorem nondeg₆ : (QuadraticMap.polarBilin
    (CFSG.LieType.Universal.Spin.quadMinus (2 + 1) (ZMod 2) (1 : ZMod 2) 1)).Nondegenerate :=
  CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite (2 + 1) (ZMod 2)
    omHirrZ

theorem mem_omega_iff_even {g : GL (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)}
    (hg : g ∈ orthogonalMinus 2 (ZMod 2) 1 1) :
    g ∈ omegaMinusTwo 2 ↔ Even (cdim6 g) := by
  have h6 : 6 ≤ Module.finrank (ZMod 2) (Fin (2 + 1 - 1) ⊕ Fin (2 + 1 - 1) ⊕ Fin 2 → ZMod 2) := by
    rw [CFSG.RankThree.PartTwo.Sec19.SimsTheoremC.finrank_minus]
  have hΩ : omegaMinusTwo 2 =
      ⁅TauCeti.QuadraticMap.orthogonalGroup
          (CFSG.LieType.Universal.Spin.quadMinus (2 + 1) (ZMod 2) (1 : ZMod 2) 1),
        TauCeti.QuadraticMap.orthogonalGroup
          (CFSG.LieType.Universal.Spin.quadMinus (2 + 1) (ZMod 2) (1 : ZMod 2) 1)⁆.comap
        (CFSG.ClassicalGroups.Orthogonal.toLinEquiv (Fin 2 ⊕ Fin 2 ⊕ Fin 2)
          (ZMod 2)).toMonoidHom := by
    rw [CFSG.RankThree.PartTwo.Sec19.SimsTheoremC.omegaMinusTwo_eq_statedOmega,
      CFSG.ClassicalGroups.Orthogonal.statedOmega_eq_comap BranchB.coe_quadMinus₆]
  rw [hΩ, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    mem_commutator_iff_even nondeg₆ h6 (mem_O_iff.1 hg), cdim6_eq_toLinEquiv]

theorem cdim6_mul_cast {g t : GL (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)}
    (hg : g ∈ orthogonalMinus 2 (ZMod 2) 1 1) (ht : t ∈ orthogonalMinus 2 (ZMod 2) 1 1) :
    (cdim6 (g * t) : ZMod 2) = cdim6 g + cdim6 t := by
  have hadd := dickson_mul nondeg₆ (mem_O_iff.1 hg) (mem_O_iff.1 ht)
  rw [← map_mul (CFSG.ClassicalGroups.Orthogonal.toLinEquiv (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)) g t,
    ← cdim6_eq_toLinEquiv, ← cdim6_eq_toLinEquiv, ← cdim6_eq_toLinEquiv] at hadd
  exact hadd

theorem not_mem_omega_of_cdim6_one {t : GL (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)}
    (ht : t ∈ orthogonalMinus 2 (ZMod 2) 1 1) (ht1 : cdim6 t = 1) : t ∉ omegaMinusTwo 2 := by
  rw [mem_omega_iff_even ht, ht1]
  decide

theorem mem_omega_or_mul_mem {g t : GL (Fin 2 ⊕ Fin 2 ⊕ Fin 2) (ZMod 2)}
    (hg : g ∈ orthogonalMinus 2 (ZMod 2) 1 1) (ht : t ∈ orthogonalMinus 2 (ZMod 2) 1 1)
    (ht1 : cdim6 t = 1) : g ∈ omegaMinusTwo 2 ∨ g * t ∈ omegaMinusTwo 2 := by
  rw [mem_omega_iff_even hg, mem_omega_iff_even ((orthogonalMinus 2 (ZMod 2) 1 1).mul_mem hg ht)]
  have hadd := cdim6_mul_cast hg ht
  rw [ht1] at hadd
  rcases Nat.even_or_odd (cdim6 g) with he | ho
  · exact Or.inl he
  · right
    rw [← ZMod.natCast_eq_zero_iff_even, hadd]
    rw [← ZMod.natCast_eq_one_iff_odd] at ho
    rw [ho]
    decide

theorem isSimpleGroup_omega : IsSimpleGroup ↥(omegaMinusTwo 2) ∧
    commutator ↥(omegaMinusTwo 2) = ⊤ ∧ ¬ ∀ x y : ↥(omegaMinusTwo 2), x * y = y * x := by
  obtain ⟨hs, hc, hna⟩ :=
    CFSG.ComponentClassification.RankTwoClassical.isSimpleGroup_statedOmega_quadMinus_small
      (K := ZMod 2) (n := 2 + 1) (Or.inr rfl)
      omHirrZ
  exact ⟨hs, hc, hna⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
  {G L : Subgroup (GLV V)} {z : GLV V} {v : V} {H₁ : Subgroup (GLV V)}
  {ψ : ↥H₁ ≃* ↥(orthogonalMinus 2 (ZMod 2) 1 1)}

namespace Ctx

variable (c : Ctx G L z v H₁ ψ)
include c

theorem z_not_mem_H : z ∉ HH G L v := by
  rw [c.mem_H_iff c.z_mem]
  exact not_mem_omega_of_cdim6_one (ψ ⟨z, c.z_mem⟩).2 c.data.ψ_z

omit [Finite V] c in
theorem psi_mul {a b : GLV V} (ha : a ∈ H₁) (hb : b ∈ H₁) :
    ((ψ ⟨a * b, H₁.mul_mem ha hb⟩ : ↥(orthogonalMinus 2 (ZMod 2) 1 1)) : GL I6 (ZMod 2)) =
      (ψ ⟨a, ha⟩ : GL I6 (ZMod 2)) * (ψ ⟨b, hb⟩ : GL I6 (ZMod 2)) := by
  rw [show (⟨a * b, H₁.mul_mem ha hb⟩ : ↥H₁) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]
  rfl

theorem mul_z_mem_H {a : GLV V} (ha : a ∈ H₁) (haH : a ∉ HH G L v) : a * z ∈ HH G L v := by
  rw [c.mem_H_iff (H₁.mul_mem ha c.z_mem), Ctx.psi_mul ha c.z_mem]
  rw [c.mem_H_iff ha] at haH
  rcases mem_omega_or_mul_mem (ψ ⟨a, ha⟩).2 (ψ ⟨z, c.z_mem⟩).2 c.data.ψ_z with h | h
  · exact absurd h haH
  · exact h

theorem relIndex_H : (HH G L v).relIndex H₁ = 2 := by
  rw [Subgroup.relIndex_eq_two_iff]
  refine ⟨z, c.z_mem, fun b hb => ?_⟩
  by_cases hbH : b ∈ HH G L v
  · refine Or.inr ⟨hbH, fun hbz => c.z_not_mem_H ?_⟩
    have : z = b⁻¹ * (b * z) := by group
    rw [this]
    exact (HH G L v).mul_mem ((HH G L v).inv_mem hbH) hbz
  · exact Or.inl ⟨c.mul_z_mem_H hb hbH, hbH⟩

theorem isSimpleGroup_H : IsSimpleGroup ↥(HH G L v) := by
  have := isSimpleGroup_omega.1
  exact c.phi.isSimpleGroup

theorem card_H : Nat.card ↥(HH G L v) = 25920 := by
  rw [Nat.card_congr c.phi.toEquiv, MC2.card_omegaMinusTwo_two]

theorem card_H₁ : Nat.card ↥H₁ = 51840 := by
  have h := ((HH G L v).subgroupOf H₁).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe c.H_le).toEquiv, c.card_H] at h
  have h2 : ((HH G L v).subgroupOf H₁).index = 2 := c.relIndex_H
  rw [h2] at h
  omega

theorem isQuasisimple_H : CFSG.Open.IsQuasisimple ↥(HH G L v) :=
  CFSG.Open.IsQuasisimple.of_mulEquiv c.phi BranchB.isQuasisimple_omegaMinusTwo_two

theorem H_perfect : ⁅HH G L v, HH G L v⁆ = HH G L v :=
  AGLEmbedding.commutator_eq_self_of_open_isQuasisimple c.isQuasisimple_H

end Ctx

end CaseII

end CFSG.CGT.Foote82
