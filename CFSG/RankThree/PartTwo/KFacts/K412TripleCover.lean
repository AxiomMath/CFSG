module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Mathlib.GroupTheory.Basic
import CFSG.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.RankThree.PartTwo.KFacts.K412

open CFSG Subgroup

theorem not_isMulCommutative_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : commutator G = ⊤) {z : G} (hz : z ∈ center G) (hz1 : z ≠ 1) (hzp : z ^ p = 1)
    (S : Sylow p G) : ¬ IsMulCommutative (S : Subgroup G) := by
  intro hSab
  have hzn : (zpowers z).Normal := Subgroup.normal_of_le_center (zpowers_le.mpr hz)
  have hzp' : IsPGroup p (zpowers z) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_eq_prime hzp hz1
  exact hz1 (eq_one_of_mem_center_of_perfect hG S hSab hz
    (hzp'.le_sylow_of_normal S (mem_zpowers z)))

section ThreePart

variable {X : Type*} [Group X] [Finite X]

theorem card_le_nine_of_three_part (hX : commutator X = ⊤) {K : Subgroup X} (hKc : K ≤ center X)
    (hK : Nat.card K = 3) {m : ℕ} (hm : ¬ 3 ∣ m) (hcard : Nat.card X = 27 * m)
    {E : Subgroup X} (hab : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (h3 : ∀ x ∈ E, x ^ 3 = 1) :
    Nat.card E ≤ 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hzK, hz1, hz3⟩ := exists_ne_one_of_card_eq_three hK
  have hE : IsPGroup 3 E := fun x => ⟨1, Subtype.ext (by simpa using h3 x x.2)⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hE
  by_contra hlt
  push Not at hlt
  have hn3 : 3 ≤ n := by
    by_contra h
    push Not at h
    have : 3 ^ n ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← hn] at this
    omega
  obtain ⟨F, hF⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) 3 (n := 3)
    (by rw [hn]; exact pow_dvd_pow 3 hn3)
  set F' := F.map E.subtype with hF'
  have hF'card : Nat.card F' = 27 := by
    rw [hF', Subgroup.card_map_of_injective E.subtype_injective, hF]
    norm_num
  have hidx : ¬ 3 ∣ F'.index := by
    have h := F'.card_mul_index
    rw [hF'card, hcard] at h
    have : F'.index = m := by omega
    rw [this]
    exact hm
  have hF'p : IsPGroup 3 F' := IsPGroup.of_card (n := 3) (by rw [hF'card]; norm_num)
  refine not_isMulCommutative_sylow hX (hKc hzK) hz1 hz3 (hF'p.toSylow hidx) ⟨⟨?_⟩⟩
  rintro ⟨_, ⟨a, -, rfl⟩⟩ ⟨_, ⟨b, -, rfl⟩⟩
  exact Subtype.ext (hab _ a.2 _ b.2)

theorem card_alternating_six_seven : Nat.card (alternatingGroup (Fin 6)) = 360 ∧
    Nat.card (alternatingGroup (Fin 7)) = 2520 := by
  refine ⟨?_, ?_⟩ <;> rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin] <;>
    rfl

end ThreePart

end CFSG.RankThree.PartTwo.KFacts.K412
