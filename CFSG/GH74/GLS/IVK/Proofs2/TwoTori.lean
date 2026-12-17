module

public import CFSG.GH74.GLS.IVK.Proofs2.Lemma118
import CFSG.Mathlib.GroupTheory.SpecificGroups.Dihedral
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Dihedral

public section

namespace CFSG.GH74.GLS.IVK.Proofs2

open Subgroup CFSG.GH74.GLS.IVK CFSG.GorensteinWalter
open scoped commutatorElement Pointwise

section Arith

end Arith

section PrimeCore

open CFSG.GH74.GLS.IVK.Proofs2.Lemma118 DihedralGroup

variable {C : Type*} [Group C] [Finite C] {k : ℕ}

theorem pPrimeCore_dihedral_odd [NeZero k] (hk : Odd k) (φ : C ≃* DihedralGroup k) :
    Nat.card (pPrimeCore 2 C) = k := by
  set R : Subgroup C := (Subgroup.zpowers (r (1 : ZMod k))).map φ.symm.toMonoidHom with hR
  have hRcard : Nat.card R = k := by
    rw [hR, Subgroup.card_map_of_injective φ.symm.injective, Nat.card_zpowers, orderOf_r_one]
  have hRn : R.Normal := by
    have hnormD : (Subgroup.zpowers (r (1 : ZMod k))).Normal := by
      refine ⟨fun n hn g => ?_⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
      have hconj : g * (r (1 : ZMod k)) ^ j * g⁻¹ = (g * r (1 : ZMod k) * g⁻¹) ^ j := (conj_zpow).symm
      rw [hconj]
      rcases conj_r g (1 : ZMod k) with h | h
      · rw [h]
        exact Subgroup.zpow_mem_zpowers _ _
      · rw [h, inv_zpow']
        exact Subgroup.zpow_mem_zpowers _ _
    exact hnormD.map _ φ.symm.surjective
  have hle : R ≤ pPrimeCore 2 C := le_pPrimeCore_of_normal R (hRcard ▸ hk)
  have hge : pPrimeCore 2 C ≤ R := by
    intro c hc
    have hodd : Odd (orderOf (φ c)) := by
      rw [MulEquiv.orderOf_eq]
      exact odd_orderOf_pPrimeCore (⟨c, hc⟩ : pPrimeCore 2 C)
    obtain ⟨i, hi⟩ := exists_r_of_odd hodd
    rw [hR, Subgroup.mem_map_equiv]
    rw [MulEquiv.symm_symm, hi]
    exact GorensteinWalter.r_mem_zpowers_r_one i
  rw [← hRcard, le_antisymm hle hge]

end PrimeCore

end CFSG.GH74.GLS.IVK.Proofs2
