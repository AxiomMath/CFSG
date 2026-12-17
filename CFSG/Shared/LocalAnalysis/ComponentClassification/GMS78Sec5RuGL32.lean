module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LocalAnalysis.ComponentClassification.GMS78Sec5RuGL32
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Sporadic.Schreier.RuElemAut

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup

public theorem card_dvd_21_of_le_normalizer_order_seven {E : Type*} [Group E] [Finite E]
    (hE : Nat.card E = 8) (hcomm : ∀ a b : E, a * b = b * a) (hsq : ∀ e : E, e * e = 1)
    {A Z : Subgroup (MulAut E)} (hZ : Nat.card Z = 7)
    (hAZ : A ≤ normalizer (Z : Set (MulAut E))) : Nat.card A ∣ 21 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e₀⟩ := nonempty_mulEquiv_of_elementary (p := 2) hcomm
    (fun a => by rw [pow_two]; exact hsq a) (n := 3) (by rw [hE]; norm_num)
  let e : MulAut E ≃* GL (Fin 3) (ZMod 2) :=
    (MulAut.congr e₀).trans (CFSG.Sporadic.RuSchreier.ruMulAutEquivGL (p := 2) 3)
  have hle : A.map e.toMonoidHom ≤ normalizer (Z.map e.toMonoidHom) :=
    (Subgroup.map_mono hAZ).trans (Subgroup.le_normalizer_map e.toMonoidHom)
  have hZc : Nat.card (Z.map e.toMonoidHom) = 7 := by
    rw [Subgroup.card_map_of_injective e.injective, hZ]
  have hN : Nat.card (normalizer (Z.map e.toMonoidHom : Set (GL (Fin 3) (ZMod 2)))) = 21 :=
    CFSG.ComponentClassification.GMS78.card_normalizer_eq_of_card_eq_seven_GL32 hZc
  have hdiv : Nat.card (A.map e.toMonoidHom) ∣ 21 := by
    have h2 := Subgroup.card_subgroup_dvd_card
      ((A.map e.toMonoidHom).subgroupOf (normalizer (Z.map e.toMonoidHom)))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hN] at h2
    exact h2
  rw [Subgroup.card_map_of_injective e.injective] at hdiv
  exact hdiv

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
