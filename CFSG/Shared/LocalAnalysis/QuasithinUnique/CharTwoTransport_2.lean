module

public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.QuasithinUnique.CharTwoTransport

namespace CFSG

public theorem Assembly.isCharTwoType_iff_isCharacteristicPType {G : Type*} [Group G] :
    Assembly.IsCharTwoType G ↔ IsCharacteristicPType G 2 :=
  forall_congr' fun _ => imp_congr Iff.rfl QuasithinUnique.charTwo_iff_isCharacteristicP

end CFSG
