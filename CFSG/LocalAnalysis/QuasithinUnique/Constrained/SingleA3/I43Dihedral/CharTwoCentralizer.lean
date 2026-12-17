module

public import CFSG.LocalAnalysis.QuasithinUnique.CharTwoInheritance
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.QuasithinUnique.I43Dihedral

variable {G : Type*} [Group G]

theorem charTwo_centralizer_of_central_involution
    (hev : CFSG.Assembly.Quasithin.quasithinEvenCharacteristic G) {S : Sylow 2 G} {z : G}
    (hz : orderOf z = 2) (hS : (S : Subgroup G) ≤ Subgroup.centralizer {z}) :
    CharTwo (Subgroup.centralizer {z} : Subgroup G) := by
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hz
    omega
  have hZp : IsPGroup 2 (Subgroup.zpowers z) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hz, pow_one]
  have hZne : Subgroup.zpowers z ≠ ⊥ := fun h => hz1 (Subgroup.zpowers_eq_bot.mp h)
  have hN := CFSG.normalizer_zpowers_eq_centralizer hz
  have hSN : (S : Subgroup G) ≤
      Subgroup.normalizer ((Subgroup.zpowers z : Subgroup G) : Set G) := by
    rw [hN]
    exact hS
  rw [← hN]
  exact hev _ ⟨Subgroup.zpowers z, hZne, hZp, rfl⟩ ⟨S, hSN⟩

theorem isPGroup_of_charTwo_of_normal_comm [Finite G] {C A : Subgroup G} (hC : CharTwo C)
    (hAC : A ≤ C) (hn : (A.subgroupOf C).Normal) (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    IsPGroup 2 A := by
  have hcore : CFSG.RankThreeCoreUniqueness.Helpers.primeComplementCore (G := C) 2 = ⊥ :=
    CFSG.RankThreeCoreUniqueness.Helpers.self_centralizing_pCore_primeComplementCore_eq_bot 2
      Nat.prime_two (Quasithin.F6.charTwo_iff_centralizer_le.mp hC)
  have : IsMulCommutative (A.subgroupOf C) :=
    ⟨⟨fun u v => Subtype.ext (Subtype.ext (hcomm _ u.2 _ v.2))⟩⟩
  have hnil : Group.IsNilpotent (A.subgroupOf C) := CommGroup.isNilpotent
  have hp : IsPGroup 2 (A.subgroupOf C) :=
    CFSG.RankThreeCoreUniqueness.Helpers.normal_nilpotent_isPGroup_of_primeComplementCore_eq_bot
      2 Nat.prime_two hcore _ hn hnil
  exact hp.of_equiv (Subgroup.subgroupOfEquivOfLe hAC)

end CFSG.QuasithinUnique.I43Dihedral
