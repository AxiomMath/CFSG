module

public import CFSG.FeitThompson.OddOrderTheorem
public import CFSG.LargeExtraspecial.S5Comp
public import CFSG.LargeExtraspecial.S5Gen2
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Assembly.Subnormal
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.LargeExtraspecial.S5

open Subgroup CFSG.Open

variable {X : Type*} [Group X]

theorem le_normalizer_of_isComponentOf [Finite X] {A C K : Subgroup X}
    (hA : IsComponentOf A K) (hC : IsComponentOf C K) : C ≤ normalizer (A : Set X) := by
  by_cases h : C = A
  · rw [h]
    exact le_normalizer
  · intro c hc
    exact mem_normalizer_of_commutes fun a ha =>
      mul_comm_of_isComponentOf_ne hC hA h hc ha

theorem isSubnormal_sup_of_isComponentOf [Finite X] {A B K : Subgroup X}
    (hA : IsComponentOf A K) (hB : IsComponentOf B K) : IsSubnormal (A ⊔ B) K := by
  set E := sSup {C : Subgroup X | IsComponentOf C K} with hE
  have hAE : A ≤ E := le_sSup hA
  have hBE : B ≤ E := le_sSup hB
  have hEK : E ≤ K := sSup_le fun C hC => hC.1
  have hnE : ((A ⊔ B).subgroupOf E).Normal := by
    refine normal_subgroupOf_of_le_normalizer ?_
    refine sSup_le fun C hC => fun c hc => mem_normalizer_sup' ?_ ?_
    · exact le_normalizer_of_isComponentOf hA hC hc
    · exact le_normalizer_of_isComponentOf hB hC hc
  have hle : ∀ k ∈ K, E.map (MulAut.conj k).toMonoidHom ≤ E := by
    intro k hk
    rw [map_le_iff_le_comap]
    refine sSup_le fun C hC => ?_
    rw [← map_le_iff_le_comap]
    exact le_sSup (CGT.Foote82.BranchAAux.isComponentOf_conj hC hk)
  have hnK : (E.subgroupOf K).Normal := by
    refine normal_subgroupOf_of_le_normalizer fun k hk => ?_
    rw [mem_normalizer_iff_map_conj_eq]
    refine le_antisymm (hle k hk) ?_
    have h2 := map_mono (f := (MulAut.conj k).toMonoidHom) (hle k⁻¹ (K.inv_mem hk))
    rwa [map_map, show (MulAut.conj k).toMonoidHom.comp (MulAut.conj k⁻¹).toMonoidHom =
      MonoidHom.id X by ext; simp [mul_assoc], map_id] at h2
  exact Open.IsSubnormal.trans
    (Quasithin.A3.subnormal_of_normal (sup_le hAE hBE) hnE)
    (Quasithin.A3.subnormal_of_normal hEK hnK)

theorem two_dvd_card_of_isQuasisimple [Finite X] {A : Subgroup X}
    (hA : CFSG.Open.IsQuasisimple A) : 2 ∣ Nat.card A := by
  by_contra h
  exact not_isSolvable_of_isQuasisimple hA
    (CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h)))

theorem odd_orderOf_of_forall [Finite X] {C : Set X} (hpow : ∀ x ∈ C, ∀ n : ℕ, x ^ n ∈ C)
    (h2 : ∀ y ∈ C, ∀ k : ℕ, y ^ (2 ^ k) = 1 → y = 1) {x : X} (hx : x ∈ C) :
    Odd (orderOf x) := by
  have hpos : orderOf x ≠ 0 := (orderOf_pos x).ne'
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hpos
  have hxm : x ^ m = 1 := by
    refine h2 _ (hpow x hx m) k ?_
    rw [← pow_mul, mul_comm, ← hkm, pow_orderOf_eq_one]
  have hdvd : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hxm
  exact Odd.of_dvd_nat hm hdvd

end CFSG.LargeExtraspecial.S5
