module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2TrCover
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6FactDefs

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {A : Type} {B : Type} [Group A] [Group B] {ρ : A →* B}

public theorem ff6m_twoRes_aux (hρ : OddCentralCover ρ) :
    (twoRes (⊤ : Subgroup A)).map ρ = twoRes (⊤ : Subgroup B) := by
  unfold twoRes
  rw [MonoidHom.map_closure]
  congr 1
  ext b
  constructor
  · rintro ⟨a, ⟨-, haodd⟩, rfl⟩
    exact ⟨Subgroup.mem_top _, haodd.of_dvd_nat (orderOf_map_dvd ρ a)⟩
  · rintro ⟨-, hbodd⟩
    obtain ⟨a, ha⟩ := hρ.surjective b
    refine ⟨a, ⟨Subgroup.mem_top _, ?_⟩, ha⟩
    have hker : a ^ orderOf b ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_pow, ha, pow_orderOf_eq_one]
    have hpow : (a ^ orderOf b) ^ Nat.card ρ.ker = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard ρ.ker hker)
    have hdvd : orderOf a ∣ orderOf b * Nat.card ρ.ker := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul]
      exact hpow
    exact (hbodd.mul hρ.odd_card_ker).of_dvd_nat hdvd

end CFSG.OddStandard.SmallF3.Omega
