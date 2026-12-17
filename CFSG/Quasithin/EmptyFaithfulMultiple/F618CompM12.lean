module

public import CFSG.Quasithin.EmptyFaithfulMultiple.F618CompBasic
public import CFSG.Sporadic.Mathieu.M12

public section

namespace CFSG.Quasithin.EmptyFaithfulMultiple

namespace F618Comp

open CFSG.Blueprint


theorem notSL2_m12 : NotSL2 ↥NativeSporadic.M12 :=
  notSL2_of_card 6 (by rw [Sporadic.Mathieu.card_M12]; norm_num)
    (by rw [Sporadic.Mathieu.card_M12]; norm_num)

theorem socle_m12 : Socle ↥NativeSporadic.M12 :=
  have := Sporadic.Mathieu.fam_m12_simplicity.2.2
  socle_of_isSimpleGroup Gold14610.m12_noncomm notSL2_m12

theorem socle_autM12 : Socle (MulAut ↥NativeSporadic.M12) :=
  have := Sporadic.Mathieu.fam_m12_simplicity.2.2
  socle_mulAut Gold14610.m12_noncomm notSL2_m12

end F618Comp

end CFSG.Quasithin.EmptyFaithfulMultiple
