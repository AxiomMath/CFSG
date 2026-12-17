module

public import CFSG.Quasithin.EmptyFaithful.S1421QA23Rows
public import CFSG.GH74.Orders.Sporadic

public section

namespace CFSG.Quasithin

namespace QA23

theorem factSporadicOrders :
    FactSporadicOrders :=
  ⟨Sporadic.Schreier.m23_card, CFSG.Sporadic.J1.card_J1, CFSG.Sporadic.J2.card_J2,
    CFSG.Sporadic.J4.card_J4, CFSG.Sporadic.HS.card_HS, CFSG.Sporadic.Ru.card_Ru⟩

end QA23

end CFSG.Quasithin
