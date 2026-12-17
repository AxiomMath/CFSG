module

public import CFSG.Quasithin.Background.A3Structure313SL2
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Quasithin.H13.A5

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin

section Groups

variable {Q P : Type*} [Group Q] [Group P]

theorem ker_le_center_of_isQuasisimple (hQ : CFSG.IsQuasisimple Q) (φ : Q →* P)
    (hφ : Function.Surjective φ) (hP : Nontrivial P) : φ.ker ≤ Subgroup.center Q := by
  rcases Monster.B.CTIB.subnormal_eq_top_or_le_center hQ (φ.normal_ker.isSubnormal) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hP
    obtain ⟨x, rfl⟩ := hφ a
    obtain ⟨y, rfl⟩ := hφ b
    have hx : φ x = 1 := MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top x)
    have hy : φ y = 1 := MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top y)
    exact hab (hx.trans hy.symm)
  · exact h

noncomputable def centerQuotEquiv [Group.IsPerfect Q] (φ : Q →* P) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center Q) : Q ⧸ Subgroup.center Q ≃* P ⧸ Subgroup.center P :=
  let ψ : Q →* P ⧸ Subgroup.center P := (QuotientGroup.mk' (Subgroup.center P)).comp φ
  have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφ
  have hψk : ψ.ker = Subgroup.center Q := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      refine mem_center_of_comm_mem_center fun y => hker ?_
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [← Subgroup.mem_center_iff.mp hx (φ y)]
      group
    · intro hx
      exact Subgroup.map_center_le_center hφ ⟨x, hx, rfl⟩
  (QuotientGroup.quotientMulEquivOfEq hψk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)

end Groups

section SL2

theorem card_mul_card_ker_of_sl2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {S : Type*} [Group S]
    (θ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →* S) (hθ : Function.Surjective θ)
    [Nontrivial S] : Nat.card S * Nat.card θ.ker = p * (p ^ 2 - 1) ∧ Nat.card θ.ker ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq := A313.isQuasisimple_sl2 hp hp5
  have hker := ker_le_center_of_isQuasisimple hq θ hθ inferInstance
  refine ⟨?_, (Subgroup.card_le_of_le hker).trans card_center_sl2_le⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup θ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective θ hθ).toEquiv] at h1
  rw [← h1, CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq (by norm_num),
    Nat.card_zmod]
  norm_num

theorem prime_eq_seven_of_sl2 {p c N : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hc1 : 1 ≤ c)
    (hc2 : c ≤ 2) (hN : N = 168 ∨ N = 360 ∨ N = 2520 ∨ N = 6048)
    (h : N * c = p * (p ^ 2 - 1)) : N = 168 ∧ p = 7 := by
  have hNc : N * c ≤ 12096 := by
    rcases hN with rfl | rfl | rfl | rfl <;> omega
  have hp24 : p ≤ 23 := by
    by_contra hlt
    push Not at hlt
    have h1 : 575 ≤ p ^ 2 - 1 := by
      have : 576 ≤ p ^ 2 := by nlinarith
      omega
    have h2 : 24 * 575 ≤ p * (p ^ 2 - 1) := Nat.mul_le_mul (by omega) h1
    omega
  interval_cases p <;> norm_num at hp <;> rcases hN with rfl | rfl | rfl | rfl <;> omega

end SL2

end CFSG.Quasithin.H13.A5
