module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Blueprint.Catalog
public import CFSG.Sporadic.J4
import CFSG.RankThree.PartTwo.Sec4.Item47Bridges
import CFSG.LieType.Chevalley.G2ThreeAutomorphismNormalForm
import CFSG.Sporadic.ONOddCore.OuterOrder
import CFSG.Sporadic.Schreier.J4SThree
public import CFSG.LocalAnalysis.ComponentInitial.SelfCentralizingCoreAutomorphisms
public import CFSG.Sporadic.Schreier.J4SSylowBase1
import CFSG.Shared.Sporadic.Schreier.J4SThree

public section

namespace CFSG.RankThree.PartTwo.Sec4

open CFSG CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

namespace Item47CoreOut

end Item47CoreOut

open CFSG.LieType.Ree (ReeTag) in
theorem inputs47Core_outG23 :
    ∀ (X : Type) [Group X], Blueprint.ChevalleyExceptionalModel X .G2 3 1 →
      ¬ 3 ∣ Nat.card (Outer X) := by
  intro X _ hX
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := exists_mulEquiv_adjointGroup_G2 hX
  have : CharP K ReeTag.G2.prime :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_three
      le_rfl hK
  obtain ⟨-, -, ⟨Θ, -, hs, hker⟩, -⟩ := G2_three_exact_automorphism_normal_form le_rfl K hK
  have hC : Nat.card (Outer (adjointGroup Tag.G2 K)) =
      Nat.card (Multiplicative (ZMod (2 * 1))) :=
    PartOne.CTP.card_outer_eq_of_hom Θ hs hker
  rw [Nat.card_congr (equivalence e).toEquiv, hC, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]
  norm_num

theorem inputs47Core_outJ4 :
    ¬ 3 ∣ Nat.card (Outer (Blueprint.NativeSporadic.Carrier .J4)) := by
  have h := @PartOne.card_outer_eq_of_mulEquiv NativeSporadic.J4 CFSG.Sporadic.J4.J _
    (Subgroup.toGroup CFSG.Sporadic.J4.J)
    (CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat)
  change ¬ 3 ∣ Nat.card (Outer NativeSporadic.J4)
  rw [h]
  exact Sec21.Hering214.not_dvd_three_card_outer_J

theorem inputs47Core_outON :
    ¬ 3 ∣ Nat.card (Outer (Blueprint.NativeSporadic.Carrier .ONan)) := by
  have h : Nat.card (Outer NativeSporadic.ON) ∣ 4 :=
    CFSG.Sporadic.ONOddCore.r3e_on_outer_order_divides_four.1
  intro h3
  exact absurd (h3.trans h) (by norm_num)

end CFSG.RankThree.PartTwo.Sec4
