module

public import CFSG.RankThree.PartTwo.Sec9.Notation
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace CFSG.RankThree.PartTwo.Sec11

public theorem Item1133Proof.le_R {G : Type} [Group G] [Finite G] {A : Subgroup G} {c : G}
    {L : Subgroup G} {a : G} {R : Subgroup G} (h : Sec9.Hyp91 G A c L a R) : A ≤ R := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set K := Subgroup.normalizer (Subgroup.zpowers c : Set G) ⊓ Subgroup.normalizer (A : Set G)
  have hAe := h.mem_partTwoF.1
  have hAK : A ≤ K := fun y hy =>
    ⟨normalizer_zpowers_of_commute
      (congrArg Subtype.val (hAe.1.is_comm.comm ⟨y, hy⟩ ⟨c, h.mem_A⟩)), Subgroup.le_normalizer hy⟩
  have hA3 : IsPGroup 3 A := fun y => ⟨1, Subtype.ext (by simpa using hAe.2 y y.2)⟩
  have hN : (Subgroup.comap K.subtype A).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hAK).mpr inf_le_right
  obtain ⟨Q, hQ⟩ := h.isSylowOf_inf
  have hle := @IsPGroup.le_sylow_of_normal 3 K _ _ hN (hA3.comap_subtype (K := K)) Q
  intro y hy
  have h1 : (⟨y, hAK hy⟩ : K) ∈ (Q : Subgroup K) := hle (Subgroup.mem_subgroupOf.mpr hy)
  have h2 : y ∈ (Q : Subgroup K).map K.subtype := ⟨_, h1, rfl⟩
  rw [hQ] at h2
  exact h2.1

end CFSG.RankThree.PartTwo.Sec11
