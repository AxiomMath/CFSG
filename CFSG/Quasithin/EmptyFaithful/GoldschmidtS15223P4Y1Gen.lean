module

public import CFSG.Quasithin.Background.A3Structure316
public import CFSG.Quasithin.Background.A4Defs

public section

namespace CFSG.Quasithin.S15223P4.Y1

variable {G : Type} [Group G]

theorem mem_oPrimeResidualOf_three {N : Subgroup G} {x : G} (hx : x ∈ N) {k : ℕ}
    (hk : orderOf x = 3 ^ k) : x ∈ oPrimeResidualOf 3 N :=
  Subgroup.subset_closure ⟨hx, k, hk⟩

theorem oPrimeResidualOf_le_of_forall {N W : Subgroup G} {p : ℕ}
    (h : ∀ x ∈ N, ∀ k : ℕ, orderOf x = p ^ k → x ∈ W) : oPrimeResidualOf p N ≤ W :=
  (Subgroup.closure_le W).mpr fun _ hx => h _ hx.1 hx.2.choose hx.2.choose_spec

theorem mem_of_orderOf_pow_of_not_dvd_relIndex {N K : Subgroup G} (hKN : K ≤ N)
    (hnorm : N ≤ Subgroup.normalizer (K : Set G)) {p : ℕ} (hp : p.Prime)
    (hidx : ¬ p ∣ K.relIndex N) {x : G} (hx : x ∈ N) {k : ℕ} (hk : orderOf x = p ^ k) :
    x ∈ K := by
  have hnormal : (K.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mpr hnorm
  set q : ↥N ⧸ K.subgroupOf N := QuotientGroup.mk ⟨x, hx⟩ with hq
  have hxk : x ^ p ^ k = 1 := by rw [← hk]; exact pow_orderOf_eq_one x
  have hqk : q ^ p ^ k = 1 := by
    rw [hq, ← QuotientGroup.mk_pow]
    have : (⟨x, hx⟩ : ↥N) ^ p ^ k = 1 := Subtype.ext hxk
    rw [this]
    rfl
  have h1 : orderOf q ∣ p ^ k := orderOf_dvd_of_pow_eq_one hqk
  have h2 : orderOf q ∣ K.relIndex N := orderOf_dvd_natCard q
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hj0 : j = 0 := by
    by_contra hne
    exact hidx (dvd_trans (hj ▸ dvd_pow_self p hne) h2)
  rw [hj0, pow_zero, orderOf_eq_one_iff] at hj
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hj)

end CFSG.Quasithin.S15223P4.Y1
