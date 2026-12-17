module

public import CFSG.Quasithin.Recognition.M22UniqueData
public import CFSG.LocalAnalysis.ComponentClassification.WittDesignM22Hexads
public meta import CFSG.Quasithin.Recognition.M22UniqueData
public meta import CFSG.LocalAnalysis.ComponentClassification.WittDesignM22Hexads
public import CFSG.Quasithin.Vol2.Ch5Sec2M23L34DataInputs
public import Certificates.Certificate7058

public section

namespace CFSG.Quasithin.H13

open CFSG.ComponentClassification.WittDesign CFSG.Quasithin.Asc94

theorem hex01_zero_one : ∀ h ∈ m22Hex01L, (0 : Fin 22) ∈ h ∧ (1 : Fin 22) ∈ h := by decide

theorem hex01_cover : ∀ x : Fin 22, x ≠ 0 → x ≠ 1 → ∃ h ∈ m22Hex01L, x ∈ h := by decide

end CFSG.Quasithin.H13
