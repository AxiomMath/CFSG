module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23Data
public meta import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23Data
public meta import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Block
public meta import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Orb
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1PermCheck
public meta import CFSG.Sporadic.Schreier.M23Gens
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23CheckInputs
public import Certificates.Certificate4088
public meta import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProper
public meta import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProperGroups
public meta import CFSG.LocalAnalysis.ComponentInitial.PGroupRankOneClassification
public meta import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionSquareFieldAction
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Block
public meta import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239ListedInputs
public meta import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeListed
public meta import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeThree
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.Equivariance
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesBorel
public meta import CFSG.LocalAnalysis.SectionRank.EvenCover.Catalog
public meta import CFSG.LocalAnalysis.SectionRank.LargeRee.SuzukiData
public meta import CFSG.LocalAnalysis.SectionRank.OddCover.CatalogOdd
public meta import CFSG.LocalAnalysis.SectionRank.SectionAssemblyBase
public meta import CFSG.LocalAnalysis.SectionRank.Sporadic.MathieuLocalBase
public meta import CFSG.LocalAnalysis.SectionRank.TitsCover
public meta import CFSG.Quasithin.Background.A3Structure318Red
public meta import CFSG.Quasithin.Background.A3Structure36A
public meta import CFSG.Quasithin.Background.A3Structure36BAction
public meta import CFSG.Quasithin.Background.A3Structure36BCase3Base
public meta import CFSG.Quasithin.Background.A3Structure36BCasesBase
public meta import CFSG.Quasithin.Background.A3Structure36BCommonBase
public meta import CFSG.Quasithin.Background.A3Structure36BFrattini
public meta import CFSG.Quasithin.Background.A3Structure36BHeisBase
public meta import CFSG.Quasithin.Background.A3Structure36BHomocyclic
public meta import CFSG.Quasithin.Background.A3Structure36BPrimeDataBase
public meta import CFSG.Quasithin.Background.A3Structure36BStarBase
public meta import CFSG.Quasithin.Background.A3Structure36Base
public meta import CFSG.Quasithin.Background.A3Structure37Base
public meta import CFSG.Quasithin.Background.A3Structure37Comm
public meta import CFSG.Quasithin.Background.A3Structure37Frattini
public meta import CFSG.Quasithin.Background.A3Structure37Schur
public meta import CFSG.Quasithin.Background.A3Structure38Part3
public meta import CFSG.Quasithin.Background.B1MoreElevenE
public meta import CFSG.Quasithin.Background.B1MoreNineG
public meta import CFSG.Quasithin.Background.B4ModelsAction
public meta import CFSG.Quasithin.Background.B4ModelsIso
public meta import CFSG.Quasithin.Background.C2Basic
public meta import CFSG.Quasithin.Background.C2Inputs
public meta import CFSG.Quasithin.Background.E1Sec4
public meta import CFSG.Quasithin.Background.E1Sec5
public meta import CFSG.Quasithin.Background.E1Sec8
public meta import CFSG.Quasithin.Background.E1Solv
public meta import CFSG.Quasithin.Background.E1Twelve
public meta import CFSG.Quasithin.Background.E3Cent
public meta import CFSG.Quasithin.Vol2.Ch1Local
public meta import CFSG.Sporadic.J4.Simple
public meta import CFSG.Sporadic.Mathieu.M12
public meta import CFSG.Sporadic.Mathieu.M24
public meta import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.proposition_4_c
public meta import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Proposition82
public meta import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2Contragredient
public meta import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2RootGroups
public meta import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.ProjectiveSemilinear
public meta import Certificates.Certificate43
import Certificates.Kernel.LocalQT.Insp.C4088b
import Certificates.Kernel.LocalQT.Insp.C4088g
public meta import Certificates.Data.CFSGNative.SectionRank.J4Local
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23Data

public section

namespace CFSG.QuasithinUnique.Vol2Native.L239

open scoped Pointwise
open CFSG.Blueprint CFSG.Sporadic.Schreier CFSG.QuasithinUnique.Setup.X1

namespace M23Insp

theorem chk_H_closed : ClosedUnder data.gens data.H :=
  Certificates.certificate4088.2.2.1

theorem chk_H_nodup : data.H.Nodup :=
  Certificates.certificate4088.2.2.2.1

theorem chk_T_nodup : data.T.Nodup :=
  List.Nodup.of_map enc KD.LQT.C4088.T_nodup

theorem valid : data.Valid where
  card_B₀ := chk_card
  H_reach := chk_H_reach
  H_closed := chk_H_closed
  H_nodup := chk_H_nodup
  ks_fix := chk_ks_fix
  R₁_reach := chk_R₁_reach
  R₂_reach := chk_R₂_reach
  R₁_nodup := chk_R₁_nodup
  R₂_nodup := chk_R₂_nodup
  R₁_sub := chk_R₁_sub
  R₂_sub := chk_R₂_sub
  B₀_not₁ := chk_B₀_not₁
  B₀_not₂ := chk_B₀_not₂
  cover := KD.LQT.C4088.cover
  lev₁ := KD.LQT.C4088.lev₁
  lev₂ := KD.LQT.C4088.lev₂
  harith := chk_harith
  T_reach := KD.LQT.C4088.T_reach
  T_nodup := chk_T_nodup
  t₀_mem := chk_t₀_mem
  Es_len := chk_Es_len
  Es_nodup := chk_Es_nodup
  Es_fix := chk_Es_fix
  Es_sq := chk_Es_sq
  Es_comm := KD.LQT.C4088.Es_comm
  noncentral := chk_noncentral
  T_len := chk_T_len
  num_M := chk_num_M
  odd_u := by decide
  num_K := chk_num_K
  odd_u' := by decide
  div₁ := chk_div₁
  div₂ := chk_div₂

end M23Insp

end CFSG.QuasithinUnique.Vol2Native.L239
