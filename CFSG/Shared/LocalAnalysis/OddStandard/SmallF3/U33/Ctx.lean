module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Ctx
import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.WreathB

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G}

public theorem rho_conj_mem_fourGrp (h : Ctx0 t L S x₁ x₂ lam rho) {f : G}
    (hf : f ∈ fourGrp x₁ x₂) : rho * f * rho⁻¹ ∈ fourGrp x₁ x₂ := by
  have hρnormB : rho ∈ Subgroup.normalizer ((baseGrp x₁ x₂ : Subgroup G) : Set G) := by
    have hmem : rho ∈ Subgroup.normalizer (⁅ctxW t x₁ x₂, zpowers rho⁆ : Subgroup G) :=
      Subgroup.normalizer_commutator_ge_right (H₁ := ctxW t x₁ x₂) (H₂ := zpowers rho)
        (Subgroup.mem_zpowers rho)
    rwa [h.comm_rho] at hmem
  have hfB : f ∈ baseGrp x₁ x₂ := by
    have hfeq := hf
    rw [(h.wreath.fourGrp_eq_omega).1] at hfeq
    have hsub : {a : G | a ∈ baseGrp x₁ x₂ ∧ a ^ 2 = 1} ⊆
        (baseGrp x₁ x₂ : Set G) := fun _ ha => ha.1
    exact (Subgroup.closure_le (K := baseGrp x₁ x₂)).mpr hsub hfeq
  have hf2 : f ^ 2 = 1 := (h.wreath.fourGrp_eq_omega).2.1.2 f hf
  have hconjB : rho * f * rho⁻¹ ∈ baseGrp x₁ x₂ :=
    (Subgroup.mem_normalizer_iff.mp hρnormB f).mp hfB
  have hconj2 : (rho * f * rho⁻¹) ^ 2 = 1 := by
    rw [conj_pow, hf2, mul_one, mul_inv_cancel]
  rw [(h.wreath.fourGrp_eq_omega).1]
  exact Subgroup.subset_closure ⟨hconjB, hconj2⟩

end CFSG.OddStandard.SmallF3.HarrisU33.S4A
