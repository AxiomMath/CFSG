module

public import CFSG.Quasithin.Vol2.Ch3E213MG41PD6
import CFSG.Mathlib.Algebra.CharP.Invertible
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.Quasithin.Ch3E213M.G41.Big

open CFSG.ComponentClassification.UnbalancedCatalog.SpChain

theorem zpow_mul_conj {G : Type*} [Group G] {a c : G} (ha : a * a = 1)
    (key : ∀ j : ℤ, a * c ^ j = c ^ (-j) * a) (j : ℤ) : c ^ j * a * c * (c ^ j * a) = c⁻¹ := by
  calc c ^ j * a * c * (c ^ j * a) = c ^ j * (a * c ^ (1 + j)) * a := by
        rw [zpow_one_add]
        group
    _ = c ^ j * (c ^ (-(1 + j)) * a) * a := by rw [key]
    _ = c⁻¹ * (a * a) := by group
    _ = c⁻¹ := by rw [ha, mul_one]

variable {k : Type} [Field k] [CharP k 2]

theorem CaseA.conj_inv [Finite k] {G₀ : Subgroup (antiSp k)} (hA : CaseA G₀)
    {z₁ z₂ z : Fin 4 → k} (hz₁ : z₁ ∈ cenT G₀) (hz₂ : z₂ ∈ cenT G₀) (hz : z ∈ cenT G₀)
    (hc : spBil (proj z₁) (proj z₂) ≠ 0) (hpz : proj z ≠ 0) :
    trv (proj z) 1 * (trv (proj z₁) 1 * trv (proj z₂) 1) * trv (proj z) 1 =
      (trv (proj z₁) 1 * trv (proj z₂) 1)⁻¹ := by
  set H := secGrp (cenT G₀) with hH
  have h₁ : trv (proj z₁) 1 ∈ H := trv_proj_mem_secGrp cenT_two hz₁
  have h₂ : trv (proj z₂) 1 ∈ H := trv_proj_mem_secGrp cenT_two hz₂
  have hp : trv (proj z) 1 ∈ H := trv_proj_mem_secGrp cenT_two hz
  have hu₁0 : proj z₁ ≠ 0 := fun h => hc (by rw [h]; simp)
  have hu₂0 : proj z₂ ≠ 0 := fun h => hc (by rw [h, map_zero])
  rcases hA with ⟨M, -, hM, -, ⟨φ⟩⟩ | h6
  · have hinvol : ∀ (u : Fin 4 → k) (hu : trv u 1 ∈ H), u ≠ 0 →
        (⟨trv u 1, hu⟩ : H) ^ 2 = 1 ∧ (⟨trv u 1, hu⟩ : H) ≠ 1 := fun u hu hu0 =>
      ⟨Subtype.ext (by simp [sq, trv_mul_self]),
        fun h => (isTransvection_trv hu0 one_ne_zero).1 (congrArg Subtype.val h)⟩
    obtain ⟨hs, hs1⟩ := hinvol _ hp hpz
    obtain ⟨ha, ha1⟩ := hinvol _ h₁ hu₁0
    obtain ⟨hb, hb1⟩ := hinvol _ h₂ hu₂0
    have h := congrArg Subtype.val (dihedral_conj_inv hM φ hs hs1 ha ha1 hb hb1)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h
  · have hmem : trv (proj z) 1 ∈ Subgroup.closure {trv (proj z₁) 1, trv (proj z₂) 1} := by
      rw [closure_eq_of_card_six h6 h₁ h₂ hc]
      exact hp
    have ha := trv_mul_self (proj z₁) 1
    have hb := trv_mul_self (proj z₂) 1
    obtain ⟨j, hj | hj⟩ := exists_zpow_of_mem_closure_pair ha hb hmem
    · exfalso
      have hcomm : trv (proj z₁) 1 * trv (proj z₂) 1 * trv (proj z) 1 *
          (trv (proj z₁) 1 * trv (proj z₂) 1)⁻¹ = trv (proj z) 1 := by
        rw [hj, (Commute.self_zpow _ j).eq, mul_inv_cancel_right]
      rw [conj_trv] at hcomm
      obtain ⟨μ, -, hμ, hμ2⟩ := trv_eq_trv hpz one_ne_zero hcomm
      rw [mul_one] at hμ2
      rw [eq_one_of_sq_eq_one hμ2, one_smul] at hμ
      exact act_ne_self (by simp [proj]) (by simp [proj]) (by simp [proj]) hc hpz hμ
    · rw [hj]
      exact zpow_mul_conj ha (inv_mul_zpow ha hb) j

end CFSG.Quasithin.Ch3E213M.G41.Big
