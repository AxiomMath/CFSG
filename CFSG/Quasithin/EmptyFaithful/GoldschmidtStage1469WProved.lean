module

public import CFSG.Quasithin.EmptyFaithful.A38c13S1469
public import CFSG.Quasithin.EmptyFaithful.R3c20A
public import CFSG.Quasithin.EmptyFaithful.R3c20W
public import CFSG.Quasithin.EmptyFaithful.S1469QC
public import CFSG.Quasithin.EmptyFaithful.S153YSMain
public import CFSG.Quasithin.EmptyFaithful.S153YA3Final
public import CFSG.Quasithin.EmptyFaithful.S153WMain
public import CFSG.Quasithin.EmptyFaithful.S146zPOne
public import CFSG.Quasithin.EmptyFaithful.S146zPTwo
public import CFSG.Quasithin.EmptyFaithful.S153ILemma122
public import CFSG.Quasithin.EmptyFaithful.S153XMain
public import CFSG.Quasithin.EmptyFaithful.R3c7Main
public import CFSG.Quasithin.EmptyFaithful.List115Native
public import CFSG.Quasithin.H13.NQCatLemma128One
public import CFSG.Quasithin.Background.C1PackS1461Five
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Ch1.InnerCoverTop
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Constrained.Setup.TopFinal

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique

theorem stage1469W_proved
    (hA37 : A37ForSQTK) (hA38 : A38ForSQTK) (hA39 : A39ForSQTK) (hE22 : E2.E22StatementNoN)
    (h2 : Stage1463Two) (h3 : Stage1463Three) (h4 : Stage1463Four) : Stage1469W :=
  stage1469W_of_main' stage1463_one_proof h2 h3 h4
    (main1469_of_named_inputsNoN hE22 QuasithinUnique.list115_proved
      (R3c20.input1469C126_of_mpb R3c20.minParabolicBlocks_holds) input1469Lin2_proved
      (input1469C61_of_s3 inputC61S3_proved input1469C61Big_proved) input1469A5J_proved
      input1469A5C567_proved
      (P1469One.input1469A5DOne_of_stages hA37 hA38 hA39 H13.NQCat.lemma128One_holds
        lemma122A_holds)
      (P1469Two.input1469A5DTwo_of_blocks hA37 hA38 hA39 H13.NQCat.lemma128One_holds
        A5.C25.rankOneLocalSolvable input1469A5J_proved)
      input1469A5Fin_proved
      (input1469B1_of_fourNoN ⟨R3c7.l2PrimeOnList115_holds, R3c7.l2SquareNotOnList115_holds,
        R3c7.u3OddNotOnList115_holds, R3c7.l3OddNotOnList115_holds⟩)
      input1469B2_proofNoN stage1463_one_proof h2 h4 stage1461Five)

end CFSG.Quasithin
