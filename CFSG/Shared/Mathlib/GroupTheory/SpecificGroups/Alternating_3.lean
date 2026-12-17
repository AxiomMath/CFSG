module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

namespace CFSG.EvenSporadicStandard.M12Std.PropA

public theorem alt5_subgroup_center {G : Type*} [Group G] {H : Subgroup G}
    (e : H ≃* alternatingGroup (Fin 5)) {h : G} (hh : h ∈ H)
    (hc : ∀ h' ∈ H, h * h' = h' * h) : h = 1 := by
  have hcomm : ∀ h' : H, (⟨h, hh⟩ : H) * h' = h' * ⟨h, hh⟩ := by
    intro h'
    ext
    exact hc h' h'.2
  have hz := alt5_center_trivial e hcomm
  exact congrArg Subtype.val hz

end CFSG.EvenSporadicStandard.M12Std.PropA

namespace CFSG.LargeExtraspecial.S11

public theorem card_le_four_of_isPGroup_alternating {T : Subgroup (alternatingGroup (Fin 5))}
    (hT : IsPGroup 2 T) : Nat.card T ≤ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hT.exists_card_eq
  have hdvd : Nat.card T ∣ 60 := by
    have := T.card_subgroup_dvd_card
    rwa [card_alternatingGroup_fin_five] at this
  rw [hn] at hdvd ⊢
  by_contra hlt
  have h3 : 3 ≤ n := by
    by_contra h
    interval_cases n <;> simp_all
  have h8 : 2 ^ 3 ∣ 60 := (pow_dvd_pow 2 h3).trans hdvd
  norm_num at h8

end CFSG.LargeExtraspecial.S11

namespace CFSG.ComponentClassification.CatalogueSchreierAlternating.DegreeSix

public theorem inner_conjugation_injective :
    Function.Injective (MulAut.conj : alternatingGroup (Fin 6) →*
      MulAut (alternatingGroup (Fin 6))) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro element helement
  have hcentral : element ∈ Subgroup.center (alternatingGroup (Fin 6)) := by
    apply Subgroup.mem_center_iff.mpr
    intro other
    have hconjugate := congrArg (fun automorphism : MulAut (alternatingGroup (Fin 6)) =>
      automorphism other) helement
    change element * other * element⁻¹ = other at hconjugate
    have heq := congrArg (fun a : alternatingGroup (Fin 6) => a * element) hconjugate
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using heq.symm
  rwa [center_alternatingGroup_six] at hcentral

end CFSG.ComponentClassification.CatalogueSchreierAlternating.DegreeSix

namespace CFSG.Quasithin.SteinbergCB

public theorem nat_card_sylow_two_alternating_five (P : Sylow 2 (alternatingGroup (Fin 5))) :
    Nat.card P = 4 := by
  rw [Sylow.card_eq_multiplicity, card_alternatingGroup_fin_five]
  have h60 : (60 : ℕ) = 2 ^ 2 * 15 := by norm_num
  rw [h60, Nat.factorization_mul_apply_of_coprime (by decide), Nat.factorization_pow,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]
  norm_num

end CFSG.Quasithin.SteinbergCB
