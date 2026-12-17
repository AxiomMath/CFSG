module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureThree.Witness
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosureSporMData
public import CFSG.RankThree.PartOne.SPOR.OuterM

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree

open CFSG.Open CFSG.Blueprint CFSG.Monster.B.Pinned
open scoped commutatorElement

section ClassTwo

variable {G : Type*} [Group G]

theorem mul_pow_three_of_commute (x y : G) (hx : Commute ⁅y, x⁆ x) (hy : Commute ⁅y, x⁆ y)
    (hc : ⁅y, x⁆ ^ 3 = 1) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  rw [class_two_pow x y hx hy 3, show Nat.choose 3 2 = 3 from rfl, hc, one_mul]

theorem pow_three_eq_one_of_commData {n : ℕ} {q : Fin n → G} {z : G}
    {M : Matrix (Fin n) (Fin n) (ZMod 3)} (hD : CommData 3 q z M) {g : G}
    (hg : g ∈ Subgroup.closure (Set.range q)) : g ^ 3 = 1 := by
  have hz3 : ∀ c ∈ Subgroup.zpowers z, c ^ 3 = 1 := by
    rintro _ ⟨k, rfl⟩
    show (z ^ k) ^ 3 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hD.orderOf_z,
      pow_orderOf_eq_one, one_zpow]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hD.pow_q i
  | one => exact one_pow 3
  | mul x y hx hy ihx ihy =>
    have hc : ⁅y, x⁆ ∈ Subgroup.zpowers z := by
      rw [commutatorElement_eq_bcomm]
      exact hD.bcomm_mem (inv_mem hy) (inv_mem hx)
    rw [mul_pow_three_of_commute x y (hD.commute_of_mem hx hc).symm
      (hD.commute_of_mem hy hc).symm (hz3 _ hc), ihx, ihy, one_mul]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

end ClassTwo

theorem dichThreeAt_of_M
    {K : Type} [Group K] [Finite K] [IsSimpleGroup K] (e : K ≃* NativeSporadic.Carrier .M) :
    DichThreeAt K := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨e'⟩ := CFSG.RankThree.PartOne.SPOR.mulEquiv_Gmat_of_simple e
  have : Finite CFSG.Monster.Generated.Gmat := Finite.of_equiv K e'.toEquiv
  have hD := CFSG.AGLEmbedding.Norton.MON5_7.tbCommData
  set U : Subgroup CFSG.Monster.Generated.Gmat :=
    Subgroup.closure (Set.range CFSG.AGLEmbedding.Norton.MON5_7.tbq) with hUdef
  have hUcard : Nat.card U = 3 ^ (12 + 1) := hD.card_eq
  have hUexp : ∀ u ∈ U, u ^ 3 = 1 := fun u hu => pow_three_eq_one_of_commData hD hu
  have hexp : ∀ u ∈ U.map e'.symm.toMonoidHom, u ^ 3 = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← map_pow, hUexp u hu, map_one]
  refine dichThreeAt_of_pair_exponent
    (KFactProofs.Stroth.WeakClosure.hasNoncommPair_three_Gmat.map e'.symm.toMonoidHom
      e'.symm.injective) (U := U.map e'.symm.toMonoidHom)
    (fun x => ⟨1, by
      rw [pow_one]
      exact Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hexp x x.2)⟩) hexp ?_
  rw [Subgroup.card_map_of_injective e'.symm.injective, hUcard]
  norm_num

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree
