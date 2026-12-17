module

public import CFSG.Foundations.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.GroupTheory.LocalCores.Layer.CentralExtension
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

namespace CFSG.Quasithin.GoldS146P

public theorem alt5_quasisimple : CFSG.IsQuasisimple ↥(alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup ↥(alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hnc : ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
    by_contra h
    push Not at h
    let _ : CommGroup (alternatingGroup (Fin 5)) :=
      { (inferInstance : Group ↥(alternatingGroup (Fin 5))) with mul_comm := fun a b => h a b }
    have hp := IsSimpleGroup.prime_card (α := alternatingGroup (Fin 5))
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
      decide
    rw [h60] at hp
    exact absurd hp (by norm_num)
  exact (CFSG.LocalCores.isQuasisimple_of_isSimpleGroup hnc).1

end CFSG.Quasithin.GoldS146P

namespace CFSG.OddStandard.AltStdSec.SwapPartner
open Subgroup

public theorem isQuasisimple_center_eq_bot_of_alt8 {G : Type*} [Group G]
    (e : G ≃* alternatingGroup (Fin 8)) : CFSG.IsQuasisimple G ∧ center G = ⊥ := by
  have : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup G := e.isSimpleGroup
  obtain ⟨a, b, hab⟩ := alt8_nonabelian
  refine CFSG.LocalCores.isQuasisimple_of_isSimpleGroup ⟨e.symm a, e.symm b, ?_⟩
  intro h
  exact hab (by simpa using congrArg e h)

end CFSG.OddStandard.AltStdSec.SwapPartner
