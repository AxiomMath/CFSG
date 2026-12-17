module

public import CFSG.GroupTheory.QuasiDihedralFusion.Defs
import CFSG.GroupTheory.QuasiDihedralFusion.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.Wreathed.OriginalAllPrime.ChapterII
open CFSG.QuasiDihedralFusion
open scoped Pointwise
variable {Γ : Type*} [Group Γ]

public theorem three_dvd_automizerIndex_of_mem [Finite Γ] (V : Subgroup Γ) {y : Γ}
    (hyN : y ∈ Subgroup.normalizer (V : Set Γ)) (hyC : y ∉ Subgroup.centralizer (V : Set Γ))
    (hy3 : y ^ 3 ∈ Subgroup.centralizer (V : Set Γ)) : 3 ∣ automizerIndex V := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [automizerIndex_eq_card_range]
  let y' : Subgroup.normalizer (V : Set Γ) := ⟨y, hyN⟩
  let ψ : V.normalizerMonoidHom.range := ⟨V.normalizerMonoidHom y', y', rfl⟩
  have hψ : orderOf ψ = 3 := by
    apply orderOf_eq_prime
    · apply Subtype.ext
      change V.normalizerMonoidHom y' ^ 3 = 1
      rw [← map_pow, normalizerMonoidHom_eq_one_iff_mem_centralizer]
      exact hy3
    · intro h
      apply hyC
      rw [← normalizerMonoidHom_eq_one_iff_mem_centralizer V y']
      exact congrArg Subtype.val h
  rw [← hψ]
  exact orderOf_dvd_natCard ψ

end CFSG.Wreathed.OriginalAllPrime.ChapterII
