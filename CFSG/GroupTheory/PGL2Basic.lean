module

public import CFSG.Quasithin.Background.F6SQTK
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2Cardinality

public section

namespace CFSG.GroupTheory

theorem isPGL2_of_mulEquiv {A B : Type} [Group A] [Group B] {q : ℕ} (e : A ≃* B)
    (h : CFSG.Quasithin.F6.IsPGL2 q B) : CFSG.Quasithin.F6.IsPGL2 q A := by
  obtain ⟨F, hF, hFfin, hFcard, ⟨eQ⟩⟩ := h
  exact ⟨F, hF, hFfin, hFcard, ⟨e.trans eQ⟩⟩

end CFSG.GroupTheory

end
