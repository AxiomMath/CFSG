module

public import CFSG.Quasithin.Background.B1MoreQuot
import CFSG.Mathlib.Data.Nat.PadicValNat

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm13_10
open CFSG.Quasithin
open scoped commutatorElement Pointwise

public theorem rkIdx_fixV_zpowers_quotHom_le {W : Type} [CommGroup W] [Finite W] {C : Subgroup W}
    {t : MulAut W} (ht : t ∈ stabSub C) :
    rkIdx (fixV (Subgroup.zpowers (quotHom C ⟨t, ht⟩))) ≤
      rkIdx (fixV (Subgroup.zpowers t)) := by
  have hle : (fixV (Subgroup.zpowers t)).map (QuotientGroup.mk' C) ≤
      fixV (Subgroup.zpowers (quotHom C ⟨t, ht⟩)) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_fixV_zpowers_iff_apply]
    have htv : t v = v := mem_fixV_zpowers_iff_apply.mp hv
    rw [QuotientGroup.mk'_apply, quotHom_mk, htv]
  have hdvd1 : (fixV (Subgroup.zpowers (quotHom C ⟨t, ht⟩))).index ∣
      ((fixV (Subgroup.zpowers t)).map (QuotientGroup.mk' C)).index :=
    Subgroup.index_dvd_of_le hle
  have hdvd2 : ((fixV (Subgroup.zpowers t)).map (QuotientGroup.mk' C)).index ∣
      (fixV (Subgroup.zpowers t)).index :=
    Subgroup.index_map_dvd _ (QuotientGroup.mk'_surjective C)
  unfold rkIdx
  exact (padicValNat_two_le_of_dvd
      (Subgroup.index_ne_zero_of_finite
        (H := (fixV (Subgroup.zpowers t)).map (QuotientGroup.mk' C))) hdvd1).trans
    (padicValNat_two_le_of_dvd
      (Subgroup.index_ne_zero_of_finite (H := fixV (Subgroup.zpowers t))) hdvd2)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm13_10
