module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KOrdBorelGeneric
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
public import CFSG.LocalAnalysis.UniquenessCase.UC22P2214e2
public import CFSG.LocalAnalysis.UniquenessCase.UC22P2214d
public import CFSG.LocalAnalysis.UniquenessCase.UC22P218d
public import CFSG.Quasithin.H13.A6S13816j
public import CFSG.Blueprint.LieModelAPI
import CFSG.Shared.LocalAnalysis.UniquenessCase.UC22P22d

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KOB

open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.PartTwo (IsOmegaMinus)

theorem kob_Sz {X : Type} [Group X] [Finite X] {n r : ℕ}
    (hX : IsSz X n) (hr : r.Prime) (hr2 : r ≠ 2) (hrn : ¬ r ∣ n) (hrq : ¬ r ∣ 2 ^ n - 1)
    (S : Sylow 2 X) {θ : MulAut X} (hθ : θ ^ r = 1)
    (hS : ∀ x ∈ (S : Subgroup X), θ x ∈ (S : Subgroup X)) : θ = 1 :=
  eq_one_of_inner_of_noR
    (CFSG.Quasithin.H13.A6.SzSec.center_eq_bot_of_isSz (CFSG.Blueprint.LieModel.suzukiModel hX).2) S
    (noR_of_not_dvd_card hr S fun hN => hrq (uc22p2214_borel_prime_Sz hX (CGT.Higman76.isSylowOf_coe_sylow S) hr hr2 hN))
    (uc22p2214_inner_of_prime_Sz hX hr hrn hθ) hθ hS

theorem kob_L2 {X : Type} [Group X] [Finite X] {n r : ℕ} (hX : IsL2 X n) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrn : ¬ r ∣ n) (hrq : ¬ r ∣ 2 ^ n - 1) (S : Sylow 2 X) {θ : MulAut X}
    (hθ : θ ^ r = 1) (hS : ∀ x ∈ (S : Subgroup X), θ x ∈ (S : Subgroup X)) : θ = 1 :=
  eq_one_of_inner_of_noR (uc22p22g_center_bot hX) S
    (noR_of_not_dvd_card hr S fun hN => hrq (uc22p2214_borel_prime_L2 hX (CGT.Higman76.isSylowOf_coe_sylow S) hr hr2 hN))
    (uc22p2214_inner_of_prime_L2 hX hr hrn hθ) hθ hS

theorem kob_Sp4 {X : Type} [Group X] [Finite X] {n r : ℕ} (hX : IsSp4 X n) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrn : ¬ r ∣ 2 * n) (hrq : ¬ r ∣ 2 ^ n - 1) (S : Sylow 2 X) {θ : MulAut X}
    (hθ : θ ^ r = 1) (hS : ∀ x ∈ (S : Subgroup X), θ x ∈ (S : Subgroup X)) : θ = 1 :=
  eq_one_of_inner_of_noR (uc22p218d_center_eq_bot_sp4 hX) S
    (noR_of_not_dvd_card hr S fun hN => hrq (uc22p2214_borel_prime_Sp4 hX (CGT.Higman76.isSylowOf_coe_sylow S) hr hr2 hN))
    (uc22p2214_inner_of_prime_Sp4 hX hr hrn hθ) hθ hS

theorem kob_U3 {Y : Type} [Group Y] [Finite Y] {n r : ℕ} (hX : IsU3 Y n)
    (hZ : Subgroup.center Y = ⊥) (hr : r.Prime) (hr2 : r ≠ 2) (hrn : ¬ r ∣ 6 * n)
    (hrq : ¬ r ∣ 2 ^ (2 * n) - 1) (S : Sylow 2 Y) {θ : MulAut Y} (hθ : θ ^ r = 1)
    (hS : ∀ x ∈ (S : Subgroup Y), θ x ∈ (S : Subgroup Y)) : θ = 1 :=
  eq_one_of_inner_of_noR hZ S
    (noR_of_not_dvd_card hr S fun hN => by
      rcases uc22p2214_borel_prime_U3 hX (CGT.Higman76.isSylowOf_coe_sylow S) hr hr2 hN with h | h
      · exact hrq (h.trans (two_pow_sub_one_dvd_two_pow_two_mul_sub_one n))
      · exact hrq (h.trans (two_pow_add_one_dvd_two_pow_two_mul_sub_one n)))
    (uc22p2214_inner_of_prime_U3 hX hr hrn hθ) hθ hS

theorem kob_Omega {X : Type} [Group X] [Finite X] {m r : ℕ} (hX : IsOmegaMinus X 4 m) (hm : 1 ≤ m)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrm : ¬ r ∣ 2 * m) (hrq : ¬ r ∣ 2 ^ (2 * m) - 1)
    (S : Sylow 2 X) {θ : MulAut X} (hθ : θ ^ r = 1)
    (hS : ∀ x ∈ (S : Subgroup X), θ x ∈ (S : Subgroup X)) : θ = 1 :=
  kob_L2 (isL2_of_isOmegaMinus_four hm hX) hr hr2 hrm hrq S hθ hS

end CFSG.LocalAnalysis.UniquenessCase.UC22.KOB

end
