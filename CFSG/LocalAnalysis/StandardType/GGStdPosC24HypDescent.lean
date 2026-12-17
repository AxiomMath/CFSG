module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyUSigned
import CFSG.LocalAnalysis.StandardType.GGStdPosC24HypSU
import CFSG.LocalAnalysis.StandardType.GGTableBNbrInnerUnitaryHypCentral

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial CFSG.Open

theorem ggTorusSignedEltSC_statedProj_hyp {n p : ℕ} {F : Type} [Field F] [Finite F]
    (h : UnitaryFieldData 2 n F) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ 2 ^ n - 1) :
    GGTorusSignedEltSC p (StatedProj (StatedSU 6 (2 ^ n) F)) := by
  obtain ⟨R, hR⟩ := exists_isHypTransport (r := 3) (ε := 0) h
  have hSU : GGTorusSignedEltSC p (StatedSU 6 (2 ^ n) F) :=
    ggTorusSignedEltSC_of_mulEquiv (hypTransport h hR).symm
      (ggTorusSignedEltSC_hypSU_three h hp hp2 hpq)
  refine ggKGLn_signedEltSC_of_centralQuotient hp
    (QuotientGroup.mk' ((StatedScalars (Fin 6) F).subgroupOf (StatedSU 6 (2 ^ n) F)))
    (QuotientGroup.mk'_surjective _) ?_ ?_ hSU
  · rw [QuotientGroup.ker_mk']
    exact scalars_le_center_statedSU
  ·
    intro hdvd
    have h1 := hdvd.trans (card_center_statedSU_dvd h.card_eq_sq (by norm_num))
    have hsub : 2 ^ n + 1 - (2 ^ n - 1) = 2 := by
      have : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hsub ▸ Nat.dvd_sub h1 hpq))

end CFSG.StandardType

end
