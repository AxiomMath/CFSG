module

public import CFSG.Quasithin.Recognition.M12AmalAutClass
public import Certificates.Certificate17039

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.M12AmalAut
open CFSG.ComponentClassification.M12Cover CFSG.Sporadic.Schreier

theorem autM12Model_eq_autModel :
    autM12Model = autModel := by
  rw [autModel_eq_closure]
  unfold autM12Model
  rw [CertificateChecks.Batch17039.bA_eq_m12A1_0, CertificateChecks.Batch17039.bB_eq_m12B1_1, CertificateChecks.Batch17039.bS_eq_m12Sigma_2]

theorem autM12PermModel
    : AutM12PermModel :=
  ⟨(MulEquiv.subgroupCongr autM12Model_eq_autModel).trans autModelEquiv⟩

theorem autM12_f6YBridge'
    (D : Type) [Group D] [Finite D] (H₁ H₂ : Subgroup D)
    (h : F6.IsYAmalgam F6.IsAutM12 H₁ H₂) :
    IsAmalgamOfGroup (RankTwoAmalgam.ofSubgroups H₁ H₂)
      (fun Y _ => Nonempty (Y ≃* MulAut quasithinM12)) :=
  autM12_f6YBridge autM12PermModel D H₁ H₂ h

end CFSG.Quasithin
