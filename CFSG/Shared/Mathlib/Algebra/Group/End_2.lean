module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
import CFSG.Mathlib.Algebra.Group.End

namespace CFSG.RankThree.Native.ONTriple
open Equiv

public theorem perm_six_pow_four_of
    {t : Perm (Fin 6)} {n : ℕ} (ht : t ^ (2 ^ n) = 1) : t ^ 4 = 1 := by
  apply perm_six_pow_four
  have h1 : orderOf t ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one ht
  have h2 : orderOf t ∣ 720 := by
    have := orderOf_dvd_card (x := t)
    simpa [Fintype.card_perm, Nat.factorial] using this
  have h3 : Nat.Coprime (orderOf t) 45 :=
    Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left n (by norm_num))
  have h4 : orderOf t ∣ 16 := h3.dvd_of_dvd_mul_right (by simpa using h2)
  exact orderOf_dvd_iff_pow_eq_one.1 h4

end CFSG.RankThree.Native.ONTriple

namespace CFSG.OddStandard.GH71.S55
variable {Y : Type*} {Γ : Type*} [Group Y] [Group Γ]

public theorem congr_not_mem_range_conj (e : Y ≃* Γ) {α : MulAut Y}
    (h : α ∉ (MulAut.conj : Y →* MulAut Y).range) :
    MulAut.congr e α ∉ (MulAut.conj : Γ →* MulAut Γ).range := by
  rintro ⟨g, hg⟩
  refine h ⟨e.symm g, (MulAut.congr e).injective ?_⟩
  rw [congr_conj_eq, e.apply_symm_apply]
  exact hg

end CFSG.OddStandard.GH71.S55
