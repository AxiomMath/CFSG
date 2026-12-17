module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.ConfinedInvolution
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.A4Defs
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem isSylowTwoOf_of_forall_normalizer [Finite G] {S I : Subgroup G} (hSI : S ≤ I)
    (hS : IsPGroup 2 S)
    (h : ∀ x ∈ I, x ∈ Subgroup.normalizer (S : Set G) → IsPGroup 2 (Subgroup.zpowers x) →
      x ∈ S) : IsSylowTwoOf S I := by
  obtain ⟨P, hP, hSP⟩ := Loc442Q.exists_sylowTwo_ge hSI hS
  have hSP' : S = P := by
    by_contra hne
    obtain ⟨x, hxP, hxS, hxN⟩ :=
      LargeExtraspecial.exists_mem_normalizer_not_mem_of_lt hP.2.1 (lt_of_le_of_ne hSP hne)
    exact hxS (h x (hP.1 hxP) hxN (hP.2.1.to_le (Subgroup.zpowers_le.mpr hxP)))
  rwa [hSP']

theorem normalizer_eq_of_le_normalizer {M C : Subgroup G} (hM : quasithinIsMaxTwoLocal M)
    (hC1 : C ≠ ⊥) (hC2 : IsPGroup 2 C) (hMC : M ≤ Subgroup.normalizer (C : Set G)) :
    Subgroup.normalizer (C : Set G) = M :=
  hM.2 _ ⟨C, hC1, hC2, rfl⟩ hMC

theorem mem_sup_iff_of_le_normalizer {H K : Subgroup G} (hK : K ≤ Subgroup.normalizer (H : Set G))
    {x : G} : x ∈ H ⊔ K ↔ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  constructor
  · intro hx
    let Q : Subgroup G :=
      { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, h * k = x}
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
          refine ⟨h₁ * (k₁ * h₂ * k₁⁻¹), H.mul_mem hh₁ ?_, k₁ * k₂, K.mul_mem hk₁ hk₂, by group⟩
          exact (Subgroup.mem_normalizer_iff.mp (hK hk₁) h₂).mp hh₂
        inv_mem' := by
          rintro _ ⟨h, hh, k, hk, rfl⟩
          refine ⟨k⁻¹ * h⁻¹ * k, ?_, k⁻¹, K.inv_mem hk, by group⟩
          have := (Subgroup.mem_normalizer_iff.mp (hK (K.inv_mem hk)) h⁻¹).mp (H.inv_mem hh)
          simpa [mul_assoc] using this }
    have hle : H ⊔ K ≤ Q :=
      sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩)
        (fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩)
    exact hle hx
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)

theorem oddCoreIn_eq_oTwoUpper [Finite G] {H : Subgroup G}
    (hodd : Odd (Nat.card (oTwoUpper H))) : oddCoreIn H = oTwoUpper H := by
  apply le_antisymm
  · intro x hx
    have hxH : x ∈ H := E3.oddCoreIn_le H hx
    have hord : Odd (orderOf x) :=
      (odd_card_oddCoreIn H).of_dvd_nat (Subgroup.orderOf_dvd_natCard (oddCoreIn H) hx)
    exact mem_oTwoUpper_of_odd hxH hord
  · exact SBd14.le_oddCoreIn_of_normalizer (oTwoUpper_le H) (le_normalizer_oTwoUpper H) hodd

theorem eq_one_of_commutator_eq_of_comm {E B : Subgroup G} {b : G} (hb2 : b ^ 2 = 1)
    (hbE : b ∈ Subgroup.normalizer (E : Set G)) (hBb : ∀ x ∈ B, x = 1 ∨ x = b)
    (hab : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hcomm : ⁅E, B⁆ = E) (hodd : Odd (Nat.card E)) :
    ∀ e ∈ E, b * e = e * b → e = 1 := by
  intro e he hbe
  have hinv := inverts_of_commutator_eq hb2 hbE hBb hab hcomm e he
  have hc : b * e * b⁻¹ = e := by rw [hbe]; group
  have he2 : e ^ 2 = 1 := by
    have : e = e⁻¹ := hc.symm.trans hinv
    calc e ^ 2 = e * e := sq e
      _ = e * e⁻¹ := by rw [← this]
      _ = 1 := mul_inv_cancel e
  have h1 : orderOf e ∣ 2 := orderOf_dvd_of_pow_eq_one he2
  have h2 : orderOf e ∣ Nat.card E :=
    Subgroup.orderOf_dvd_natCard E he
  have h3 : Odd (orderOf e) := hodd.of_dvd_nat h2
  have h4 : orderOf e = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · rw [h] at h3; exact absurd h3 (by decide)
  exact orderOf_eq_one_iff.mp h4

end CFSG.Quasithin
