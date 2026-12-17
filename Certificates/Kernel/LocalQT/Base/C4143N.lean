module

public import Certificates.Kernel.LocalQT.Base.C4143D
public import Certificates.Kernel.SporSch.Ru.RowsGen
public import Certificates.Data.Kernel.LocalQT.BaseT
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicRuInputs
public import CFSG.GroupTheory.Fitting.CharacteristicP
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public import CFSG.LocalAnalysis.QuasithinUnique.K1.Interface
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicBaseVec
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicRep
public import CFSG.Sporadic.Ru
public import CFSG.Sporadic.Th.F2Spec
public import Certificates.Certificate113
public import CFSG.Foundations.Catalog

set_option maxRecDepth 100000

public section

namespace CFSG.KD.LQT.C4143

@[expose] noncomputable def famN (c : Nat) : Bool :=
  CFSG.KC.LQT.BT.nodesT 4060 12 CFSG.QuasithinUnique.K1.SporadicPerm.ruProg TF (Nat.mul c 8) 8

end CFSG.KD.LQT.C4143

#kss_each CFSG.KD.LQT.C4143.N CFSG.KD.LQT.C4143.famN 26

end

namespace CFSG.QuasithinUnique.A5.Kc3SporRu
open CFSG.QuasithinUnique.K1.SporadicPerm
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Ru.Native (ruData)

public theorem ru_ta : (tab ruData.n (a ruData)).toArray = ruTa := by
  have : tab ruData.n (a ruData) = ruTa.toList := by
    rw [tab_eq_of_rep (n := ruData.n) _ (a ruData) (rep_a CFSG.Sporadic.Ru.ruFacts.toBaseFacts)]
    simp [ruTa]
  rw [this, Array.toArray_toList]

end CFSG.QuasithinUnique.A5.Kc3SporRu

namespace CFSG.QuasithinUnique.A5.Kc3SporRu
open CFSG.QuasithinUnique.K1.SporadicPerm
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Ru.Native (ruData)

public theorem ru_tb : (tab ruData.n (b ruData)).toArray = ruTb := by
  have : tab ruData.n (b ruData) = ruTb.toList := by
    rw [tab_eq_of_rep (n := ruData.n) _ (b ruData) (rep_b CFSG.Sporadic.Ru.ruFacts.toBaseFacts)]
    simp [ruTb]
  rw [this, Array.toArray_toList]

end CFSG.QuasithinUnique.A5.Kc3SporRu
