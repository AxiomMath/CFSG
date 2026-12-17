module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public section

namespace CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups

open Subgroup

def IsExtraspecialExpP (p n : ℕ) (Q : Type) [Group Q] : Prop :=
  Nat.card Q = p ^ (1 + 2 * n) ∧ Monoid.exponent Q = p ∧
    commutator Q = center Q ∧ Nat.card (center Q) = p

end CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem covbarj2_card_q {B : Type} [Group B] {Q : Subgroup B}
    (hQ : CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups.IsExtraspecialExpP 3 1 ↥Q) :
    Nat.card ↥Q = 27 := by
  unfold CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups.IsExtraspecialExpP at hQ
  rw [hQ.1]
  norm_num

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem isPGroup_of_isExtraspecialExpP
    {G : Type} [Group G] {Q : Subgroup G}
    (hQ : CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups.IsExtraspecialExpP 3 1 ↥Q) :
    IsPGroup 3 Q := by
  have hQdef := hQ
  unfold CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups.IsExtraspecialExpP at hQdef
  obtain ⟨hQcard, -, -, -⟩ := hQdef
  refine IsPGroup.of_card (n := 3) ?_
  rw [hQcard]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups (IsExtraspecialExpP)
open Subgroup
open CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups (IsExtraspecialExpP)

public theorem k891xshape_extra_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    {p n : ℕ} (h : IsExtraspecialExpP p n A) : IsExtraspecialExpP p n B := by
  unfold IsExtraspecialExpP at h ⊢
  obtain ⟨hcard, hexp, hcomm, hcenter⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv]; exact hcard
  · rw [← Monoid.exponent_eq_of_mulEquiv e]; exact hexp
  · have h1 : (commutator A).map e.toMonoidHom = commutator B := by
      rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr e.surjective]
      rfl
    have h2 : (center A).map e.toMonoidHom = center B := Subgroup.map_center_eq e
    rw [← h1, hcomm, h2]
  · have hcard : Nat.card (center B) = Nat.card (center A) := by
      rw [← Subgroup.map_center_eq e]
      exact (Nat.card_congr
        (Subgroup.equivMapOfInjective (center A) e.toMonoidHom e.injective).toEquiv).symm
    rw [hcard]; exact hcenter

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.RankThreeUC.SmallClassTwoGroups (IsExtraspecialExpP)

public theorem covgquasi_pow_three {G : Type} [Group G] {Q : Subgroup G}
    (hQ : IsExtraspecialExpP 3 1 ↥Q) (a : G) (ha : a ∈ Q) : a ^ 3 = 1 := by
  unfold IsExtraspecialExpP at hQ
  have := Monoid.pow_exponent_eq_one (⟨a, ha⟩ : Q)
  rw [hQ.2.1] at this
  exact congrArg Subtype.val this

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
