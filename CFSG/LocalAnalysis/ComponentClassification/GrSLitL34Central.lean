module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitConn
public import CFSG.LocalAnalysis.ComponentClassification.Sol78Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

public section

namespace CFSG.ComponentClassification.GrSLit

open CFSG Subgroup CFSG.ComponentClassification.UnbalancedLayer
  CFSG.ComponentClassification.UnbalancedCorr CFSG.ComponentClassification.UnbalancedGS
  CFSG.ComponentClassification.GSLit
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)

namespace L34Central

variable {G : Type} [Group G] [Finite G]

theorem le_index_of_l34 {J : Subgroup G} (h : IsL34Type (J ⧸ Open.fusionZStar J)) :
    20160 ≤ (pPrimeCore 2 ↥J).index := by
  have h1 : (Open.fusionZStar ↥J).index = 20160 := by
    rw [index_eq_card]
    exact GSThmB.card_of_lieModel_L34 h
  have h2 : (Open.fusionZStar ↥J).index ∣ (pPrimeCore 2 ↥J).index :=
    index_dvd_of_le (Sol78.pPrimeCore_le_fusionZStar ↥J)
  rw [h1] at h2
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) h2

omit [Finite G] in
theorem two_dvd_card_of_l34 {J : Subgroup G} (h : IsL34Type (J ⧸ Open.fusionZStar J)) :
    2 ∣ Nat.card J := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Open.fusionZStar ↥J),
    GSThmB.card_of_lieModel_L34 h]
  exact Dvd.dvd.mul_right (by norm_num) _

end L34Central

end CFSG.ComponentClassification.GrSLit
