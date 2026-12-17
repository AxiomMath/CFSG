module

public import CFSG.CGT.PushingUpLit.LIT.Foote.Final
public import CFSG.CGT.PushingUpLit.LIT.Foote.L54
public import CFSG.CGT.PushingUpLit.LIT.Foote.L55
public import CFSG.CGT.PushingUpLit.LIT.Foote.L56Done
public import CFSG.LocalAnalysis.ComponentClassification.Asc76L28
public import CFSG.LocalAnalysis.ComponentClassification.Asc76XMain
import CFSG.Shared.Goldschmidt.Final

public section

namespace CFSG.CGT.PushingUpLit.LIT.Foote

open CFSG.ComponentClassification

theorem footeNonsolvableSimple_holds :
    FooteNonsolvableSimple :=
  footeNonsolvableSimple_of_inputs AschbacherTheorem3.theorem_3_holds
    (Asc76X.asc76Theorem1_of_lemma28 Asc76.asc76Lemma28)
    (lemma_5_4 AschbacherTheorem3.theorem_3_holds) lemma_5_5
    (lemma_5_6_holds AschbacherTheorem3.theorem_3_holds)

end CFSG.CGT.PushingUpLit.LIT.Foote
