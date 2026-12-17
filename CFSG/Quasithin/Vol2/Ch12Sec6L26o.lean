module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

public section

namespace CFSG.Quasithin.H13

open scoped commutatorElement

namespace S126Cop

variable {G : Type} [Group G]

theorem eq_one_of_fix {W : Type} [Group W] (h2 : ∀ w : W, w ^ 2 = 1) (f : W →* W)
    (hf3 : ∀ w, f (f (f w)) = w) {w : W} (hfix : f (w⁻¹ * f w) = w⁻¹ * f w) :
    w⁻¹ * f w = 1 := by
  have htel : (w⁻¹ * f w) * f (w⁻¹ * f w) * f (f (w⁻¹ * f w)) = 1 := by
    simp only [map_mul, map_inv, hf3]
    group
  rw [hfix, hfix] at htel
  have h3 : (w⁻¹ * f w) ^ 3 = 1 := by rw [pow_succ, sq]; exact htel
  calc w⁻¹ * f w = (w⁻¹ * f w) ^ 3 * ((w⁻¹ * f w) ^ 2)⁻¹ := by group
    _ = 1 := by rw [h3, h2, inv_one, mul_one]

theorem two_pow_ten_le {A : Type} [Group A] [Finite A] (hA : IsPGroup 2 A) (f : MulAut A)
    (hf : f ^ 11 = 1) (hf1 : f ≠ 1) : 2 ^ 10 ≤ Nat.card A := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Subgroup A := MonoidHom.eqLocus f.toMonoidHom (MonoidHom.id A)
  have hF : ∀ a, a ∈ F ↔ f a = a := fun a => Iff.rfl
  set σ : Equiv.Perm A := MulAut.toPerm (M := A) f with hσ
  have hσ11 : σ ^ 11 ^ 1 = 1 := by rw [hσ, pow_one, ← map_pow, hf, map_one]
  have hmod := Equiv.Perm.card_compl_supportFinset_modEq hσ11
  have hFc : σ.supportFinsetᶜ.card = Nat.card F := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun a => by
      simp only [Finset.mem_compl, Equiv.Perm.mem_supportFinset_iff, not_not]
      exact (hF a).symm
  obtain ⟨n, hn⟩ := hA.exists_card_eq
  have hdvd : Nat.card F ∣ 2 ^ n := hn ▸ Subgroup.card_subgroup_dvd_card F
  obtain ⟨m, hmn, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hlt : m < n := by
    rcases lt_or_eq_of_le hmn with h | h
    · exact h
    · exfalso
      apply hf1
      have hFtop : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hm, hn, h])
      ext a
      have : a ∈ F := hFtop ▸ Subgroup.mem_top a
      exact (hF a).mp this
  rw [hFc, hm, Fintype.card_eq_nat_card, hn] at hmod
  have h11 : 11 ∣ 2 ^ n - 2 ^ m := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by norm_num)
    hlt.le)).mp hmod
  have e : 2 ^ n - 2 ^ m = 2 ^ m * (2 ^ (n - m) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [e] at h11
  have hcop : Nat.Coprime 11 (2 ^ m) := Nat.Coprime.pow_right m (by norm_num)
  have h11' := hcop.dvd_of_dvd_mul_left h11
  have hd : 10 ≤ n - m := by
    by_contra hd
    push Not at hd
    have h1 : 1 ≤ n - m := by omega
    interval_cases (n - m) <;> norm_num at h11'
  calc 2 ^ 10 ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by norm_num) hd
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n m)
    _ = Nat.card A := hn.symm

end S126Cop

end CFSG.Quasithin.H13
