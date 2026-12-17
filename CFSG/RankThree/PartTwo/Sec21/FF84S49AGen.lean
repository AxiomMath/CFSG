module

public import CFSG.RankThree.PartTwo.Sec21.FF84Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.RingTheory.Ideal.Defs

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF84.S4

open CFSG CFSG.RankThree.PartTwo.Sec21 CFSG.RankThree.PartTwo.Sec21.FF84

theorem perm6_normal_two_group {N : Subgroup (Equiv.Perm (Fin 6))} (hN : N.Normal)
    (hp : IsPGroup 2 N) : N = ⊥ := by
  have := hN
  refine S6_normal_two_group N (fun x hx => ?_)
  obtain ⟨k, hk⟩ := hp ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

theorem normal_two_of_S6 {G : Type} [Group G] {H N : Subgroup G}
    (e : ↥H ≃* Equiv.Perm (Fin 6)) (hNH : N ≤ H) (hnor : H ≤ Nor N) (hp : IsPGroup 2 N) :
    N = ⊥ := by
  set N' : Subgroup ↥H := N.subgroupOf H with hN'
  have hnorm : N'.Normal := ⟨fun x hx l => by
    show ((l * x * l⁻¹ : ↥H) : G) ∈ N
    have h1 : (l : G) ∈ Nor N := hnor l.2
    have h2 : (x : G) ∈ N := hx
    have h3 := (Subgroup.mem_normalizer_iff.1 h1 (x : G)).1 h2
    simpa using h3⟩
  set M : Subgroup (Equiv.Perm (Fin 6)) := N'.map e.toMonoidHom with hM
  have : M.Normal := Subgroup.Normal.map hnorm _ e.surjective
  have hMbot : M = ⊥ := by
    refine S6_normal_two_group M (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
    obtain ⟨k, hk⟩ := hp ⟨(x : G), hx⟩
    refine ⟨k, ?_⟩
    have hk' : (x : G) ^ 2 ^ k = 1 := congrArg Subtype.val hk
    have : x ^ 2 ^ k = 1 := Subtype.ext (by simpa using hk')
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_pow, this, map_one]
  rw [eq_bot_iff]
  intro g hg
  have hgH : g ∈ H := hNH hg
  have hmem : (⟨g, hgH⟩ : ↥H) ∈ N' := hg
  have : e ⟨g, hgH⟩ ∈ M := ⟨_, hmem, rfl⟩
  rw [hMbot, Subgroup.mem_bot] at this
  have := e.injective (this.trans (map_one e).symm)
  rw [Subgroup.mem_bot]
  exact congrArg Subtype.val this

theorem mem_of_sq_one_sup {G : Type} [Group G] {A N : Subgroup G}
    (hc : ∀ a ∈ A, ∀ n ∈ N, a * n = n * a) (hA3 : ∀ a ∈ A, a ^ 3 = 1) {z : G}
    (hz : z ∈ A ⊔ N) (hz2 : z * z = 1) : z ∈ N := by
  obtain ⟨a, ha, n, hn, rfl⟩ := exists_mul_of_mem_sup_of_comm hc hz
  have hcm : Commute a n := hc a ha n hn
  have h3 : (a * n) ^ 3 = a * n := by
    calc (a * n) ^ 3 = (a * n) * (a * n * (a * n)) := by rw [pow_succ', pow_two]
      _ = a * n := by rw [hz2, mul_one]
  rw [hcm.mul_pow, hA3 a ha, one_mul] at h3
  rw [← h3]
  exact N.pow_mem hn 3

theorem zpowers_comm_of {G : Type} [Group G] {c : G} {N : Subgroup G} (hN : N ≤ Cen c) :
    ∀ a ∈ Subgroup.zpowers c, ∀ n ∈ N, a * n = n * a := by
  intro a ha n hn
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  have : Commute c n := (Subgroup.mem_centralizer_singleton_iff.1 (hN hn)).symm
  exact (this.zpow_left i).eq

end CFSG.RankThree.PartTwo.Sec21.FF84.S4
