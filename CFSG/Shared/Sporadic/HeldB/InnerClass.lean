module

public import CFSG.Sporadic.HeldB.InnerRestrict
import CFSG.Sporadic.HeldB.InnerClass

namespace CFSG.ComponentClassification.CatFactsSmall.He
open CFSG.Certificates
open CFSG.Sporadic.Schreier
open CFSG.Sporadic.HeldB
open Subgroup

public theorem heInnerGrp0_eq : heInnerGrp0 = centralizerIn heP (heGenPerm 0) :=
  (oddCore_eq_bot_of_restrict heInnerGrp0_le heA0_mem_grp0 heA0_ne_one
    heDelta0_injective heInnerGrp0_stab heA0_fix heInnerRes0_range (v := 8)
    (by rw [card_heX0]; norm_num) oddWitness_heX0 (by rw [card_heP_cent0, card_heX0])).1

end CFSG.ComponentClassification.CatFactsSmall.He
