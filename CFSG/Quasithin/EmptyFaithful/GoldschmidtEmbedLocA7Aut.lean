module

public import CFSG.LieType.SteinbergBRSmallAltSylow
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.Quasithin.EmbedLoc

open Equiv Subgroup CFSG.LieType.SteinbergBR.SmallAlt
  CFSG.ComponentClassification.OuterAutomorphisms

abbrev Alt7 : Type := alternatingGroup (Fin 7)

theorem normalizer_sylow_alt7 (D : Sylow 2 Alt7) {x : Alt7}
    (hx : x ∈ normalizer ((D : Subgroup Alt7) : Set Alt7)) : x ∈ (D : Subgroup Alt7) := by
  obtain ⟨P, hP⟩ := exists_selfNormalizing_seven
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Alt7 P D
  have hxn : g⁻¹ * x * g ∈ normalizer ((P : Subgroup Alt7) : Set Alt7) := by
    rw [Subgroup.mem_normalizer_iff] at hx ⊢
    intro y
    have h1 := hx (g * y * g⁻¹)
    rw [mem_conj_sylow, mem_conj_sylow] at h1
    simpa [mul_assoc] using h1
  have hP' : normalizer ((P : Subgroup Alt7) : Set Alt7) = (P : Subgroup Alt7) := hP
  rw [hP'] at hxn
  exact (mem_conj_sylow P g x).2 hxn

theorem alt7_aut_eq_one_of_odd (σ : MulAut Alt7) (hodd : Odd (orderOf σ)) (D : Sylow 2 Alt7)
    (hσ : ∀ x : Alt7, x ∈ (D : Subgroup Alt7) ↔ σ x ∈ (D : Subgroup Alt7)) : σ = 1 := by
  have hq : (QuotientGroup.mk σ : Outer Alt7) = 1 := by
    obtain ⟨k, hk⟩ := isPGroup_outer_seven (QuotientGroup.mk σ : Outer Alt7)
    have hdvd : orderOf (QuotientGroup.mk σ : Outer Alt7) ∣ orderOf σ :=
      orderOf_map_dvd (QuotientGroup.mk' (inner Alt7)) σ
    exact eq_one_of_odd_of_pow (hodd.of_dvd_nat hdvd) hk
  obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff σ).mp hq
  have hcN : c ∈ normalizer ((D : Subgroup Alt7) : Set Alt7) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have := hσ x
    rw [← hc] at this
    simpa [MulAut.conj_apply] using this
  have hcD : c ∈ (D : Subgroup Alt7) := normalizer_sylow_alt7 D hcN
  obtain ⟨k, hk⟩ := D.isPGroup ⟨c, hcD⟩
  have hck : c ^ (2 ^ k) = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  refine eq_one_of_odd_of_pow hodd (k := k) ?_
  rw [← hc, ← map_pow, hck, map_one]

end CFSG.Quasithin.EmbedLoc
