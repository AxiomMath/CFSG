module

public import CFSG.Quasithin.Background.B1MoreTenA
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3
import CFSG.Shared.Open.LocalVocabulary_3

public section

namespace CFSG.Quasithin

open CFSG.Open
open scoped commutatorElement

namespace B1Red

section Group

variable {Ω : Type*} [Group Ω]

theorem mem_of_two_pow_mem_of_odd {N : Subgroup Ω} {x : Ω} {j : ℕ} (hx : x ^ 2 ^ j ∈ N)
    (ho : Odd (orderOf x)) : x ∈ N := by
  have hcop : Nat.Coprime (2 ^ j) (orderOf x) :=
    Nat.Coprime.pow_left j (Nat.coprime_two_left.2 ho)
  exact (Subgroup.zpowers_le.2 hx) (A4.mem_zpowers_pow_of_coprime hcop)

theorem odd_orderOf_of_isPGroup_three {R : Subgroup Ω} (h : IsPGroup 3 R) {x : Ω} (hx : x ∈ R) :
    Odd (orderOf x) := by
  obtain ⟨i, hi⟩ := IsPGroup.iff_orderOf.1 h ⟨x, hx⟩
  rw [Subgroup.orderOf_mk] at hi
  rw [hi]
  exact Odd.pow (by decide)

end Group

section K0Basic

variable {Ω : Type*} [Group Ω] {T K : Subgroup Ω}

theorem conjClosure_le_sup : conjClosure K T ≤ T ⊔ K :=
  conjClosure_le fun _ hh _ hz =>
    (T ⊔ K).mul_mem ((T ⊔ K).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hz))
      ((T ⊔ K).inv_mem (Subgroup.mem_sup_left hh))

theorem le_normalizer_conjClosure_sup : T ⊔ K ≤ Subgroup.normalizer (conjClosure K T : Set Ω) :=
  sup_le (le_normalizer_conjClosure K T)
    ((le_conjClosure K T).trans Subgroup.le_normalizer)

theorem sup_le_conjClosure_sup : T ⊔ K ≤ conjClosure K T ⊔ T :=
  sup_le le_sup_right ((le_conjClosure K T).trans le_sup_left)

theorem odd_mem_conjClosure (hT : IsPGroup 2 T) {x : Ω} (hx : x ∈ T ⊔ K)
    (ho : Odd (orderOf x)) : x ∈ conjClosure K T :=
  mem_of_odd_orderOf_of_mem_sup hT (le_normalizer_conjClosure K T)
    (sup_le_conjClosure_sup hx) ho

end K0Basic

section K0

variable {Ω : Type*} [Group Ω] [Finite Ω] {T K : Subgroup Ω}

theorem le_pCoreOf_three_of_subnormal (hK : Nat.card ↥K = 3) {H : Subgroup Ω}
    (hsub : IsSubnormal K H) : K ≤ pCoreOf 3 H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : IsPGroup 3 ↥K := IsPGroup.of_card (n := 1) (by rw [hK]; simp)
  have h1 : K ≤ pCoreOf 3 K :=
    CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 3 le_rfl Subgroup.le_normalizer h3
  exact h1.trans (A4.pCoreOf_le_of_subnormal 3 hsub)

theorem conjClosure_le_pCoreOf_three (hK : Nat.card ↥K = 3) (hsub : IsSubnormal K (T ⊔ K)) :
    conjClosure K T ≤ pCoreOf 3 (T ⊔ K) := by
  refine conjClosure_le fun h hh z hz => ?_
  exact LinearAlgebra.RootGroupSL.pCoreOf_conj_mem 3 (Subgroup.mem_sup_left hh)
    (le_pCoreOf_three_of_subnormal hK hsub hz)

theorem isPGroup_conjClosure (hK : Nat.card ↥K = 3) (hsub : IsSubnormal K (T ⊔ K)) :
    IsPGroup 3 ↥(conjClosure K T) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (CFSG.LieType.BorelTits.pCoreOf_isPGroup 3 (T ⊔ K)).to_le
    (conjClosure_le_pCoreOf_three hK hsub)

theorem commute_conjClosure_pCoreOf (hK : Nat.card ↥K = 3) (hsub : IsSubnormal K (T ⊔ K)) :
    ∀ x ∈ conjClosure K T, ∀ q ∈ pCoreOf 2 (T ⊔ K), x * q = q * x := by
  intro x hx q hq
  have hodd : ∀ r ∈ conjClosure K T, Odd (orderOf r) := fun r hr =>
    odd_orderOf_of_isPGroup_three (isPGroup_conjClosure hK hsub) hr
  have hn : ∀ h ∈ T ⊔ K, ∀ r ∈ conjClosure K T, h * r * h⁻¹ ∈ conjClosure K T :=
    fun h hh r hr => B19Aux.conj_mem_of_le_normalizer le_normalizer_conjClosure_sup hh hr
  exact (pCoreOf_commute_of_odd_normal conjClosure_le_sup hn hodd q hq x hx).symm

theorem conjClosure_inf_pCoreOf (hK : Nat.card ↥K = 3) (hsub : IsSubnormal K (T ⊔ K)) :
    conjClosure K T ⊓ pCoreOf 2 (T ⊔ K) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  have hQ2 : IsPGroup 2 ↥(pCoreOf 2 (T ⊔ K)) := CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 (T ⊔ K)
  obtain ⟨j, hj⟩ := hQ2 ⟨x, hx.2⟩
  exact eq_one_of_odd_orderOf
    (odd_orderOf_of_isPGroup_three (isPGroup_conjClosure hK hsub) hx.1) (n := j)
    (congrArg Subtype.val hj)

theorem isSolvable_sup (hT : IsPGroup 2 T) (hK : Nat.card ↥K = 3)
    (hsub : IsSubnormal K (T ⊔ K)) : Group.IsSolvable ↥(T ⊔ K) := by
  have h3 : IsPGroup 3 ↥(conjClosure K T) := isPGroup_conjClosure hK hsub
  have : Group.IsNilpotent ↥(conjClosure K T) := h3.isNilpotent
  have : Group.IsNilpotent ↥T := hT.isNilpotent
  have hS : Group.IsSolvable ↥(conjClosure K T ⊔ T) :=
    isSolvable_sup_of_isSolvable_of_le_normalizer (le_normalizer_conjClosure K T)
  exact Group.isSolvable_of_isSolvable_injective
    (f := (Subgroup.inclusion (sup_le_conjClosure_sup : T ⊔ K ≤ conjClosure K T ⊔ T)))
    (Subgroup.inclusion_injective _)

end K0

end B1Red

end CFSG.Quasithin
