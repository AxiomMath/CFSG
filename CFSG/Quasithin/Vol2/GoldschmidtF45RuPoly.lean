module
public import CFSG.Quasithin.Vol2.GoldschmidtF45RuArr
public import CFSG.Quasithin.Vol2.GoldschmidtF45RuLayers
public import CFSG.Quasithin.Vol2.GoldschmidtF45RuLocalMain


public section

namespace CFSG.Quasithin.H13.F45Ru

open CFSG.Quasithin CFSG.Sporadic.Schreier.Tits CFSG.RuF45 CFSG.Monster.B.Co2
  CFSG.Monster.B.Co2.Native

local notation "TA" => CFSG.Sporadic.Schreier.Tits.titsA

theorem ofCode_zero : ofCode 0 = (Sum.inl 0 : Vtx) := ofCode_inl (by norm_num)

theorem ofCode_1755 : ofCode 1755 = (Sum.inr 0 : Vtx) := ofCode_inr (by norm_num) (by norm_num)

end CFSG.Quasithin.H13.F45Ru
