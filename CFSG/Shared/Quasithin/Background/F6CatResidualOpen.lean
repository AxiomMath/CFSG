module

public import CFSG.Quasithin.Background.F6Cat
import CFSG.Quasithin.Background.F6CatResidualOpen
import CFSG.Quasithin.Background.F6F613
import CFSG.Quasithin.Background.GoldschmidtAmalgam
import CFSG.Quasithin.Background.GoldschmidtAmalgamLargeV
import CFSG.Quasithin.Background.GoldschmidtAmalgamPair

namespace CFSG.GH74.QTGen4.Leaves.S331
open CFSG.Quasithin

public theorem theoremF618Cat_holds
    : F6.TheoremF618Cat :=
  F6.theoremF618Cat_of_residualRest (F6.f618ResidualRest_of_remaining
    (F6.f618ResidualRemaining_of_goldschmidt (F6.goldschmidtS3ListCat_of_charTwoLarge
      (F6.goldschmidtCharTwoLarge_of_pair F6.GoldAmLarge.goldschmidtCharTwoLargePair_holds.{0}))))

end CFSG.GH74.QTGen4.Leaves.S331
