module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L122APerfect
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Background.FLcGrp
public import CFSG.Quasithin.EmptyFaithful.S151V4

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.Quasithin.FLc
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem s151v_eq_of_card_four {A E : Subgroup G} (hE : E ≤ A) (h4 : Nat.card A = 4) {z w : G} (hz : z ∈ E)
    (hw : w ∈ E) (hz1 : z ≠ 1) (hw1 : w ≠ 1) (hzw : z ≠ w) : E = A := by
  classical
  have hfin : Fintype E := Fintype.ofFinite E
  have h3 : 2 < Nat.card E := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.two_lt_card_iff.mpr ⟨1, ⟨z, hz⟩, ⟨w, hw⟩, ?_, ?_, ?_⟩
    · intro h; exact hz1 (congrArg Subtype.val h).symm
    · intro h; exact hw1 (congrArg Subtype.val h).symm
    · intro h; exact hzw (congrArg Subtype.val h)
  have hdvd : Nat.card E ∣ 4 := h4 ▸ Subgroup.card_dvd_of_le hE
  have h4' : Nat.card E = 4 := by
    have hle : Nat.card E ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hc : Nat.card E
    · omega
    · exact rfl
  exact Subgroup.eq_of_le_of_card_ge hE (by omega)

end CFSG.Quasithin
