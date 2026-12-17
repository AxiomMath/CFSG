module

public import CFSG.GH74.KGroups.U33Inputs
public import CFSG.Quasithin.Recognition.CertU33DcPG
import CFSG.GH74.KGroups.U33

namespace CFSG.ASVolI
open CFSG.Quasithin
set_option linter.unusedSectionVars false

public theorem burnsideF4m_u33_equiv_QP :
    Nonempty (U33G ≃* ↥CFSG.GH74.KGroups.U33.QP.originalSubgroup) := by
  obtain ⟨e3⟩ := CFSG.Quasithin.u33Pres_mulEquiv_perm
  have hsz : CFSG.Quasithin.u33Gens.size = 5 := Certificates.certificate8080.1
  have hset : {g | ∃ k < CFSG.Quasithin.u33Gens.size,
      CFSG.Monster.B.Co2.permOfArr 28 CFSG.Quasithin.u33Gens[k]! = g} =
      Set.range CFSG.Quasithin.u33Img := by
    ext g
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hsz] at hk
      exact ⟨⟨k, hk⟩, (CFSG.Quasithin.permOfArr_u33Gens ⟨k, hk⟩).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [hsz]; exact k.2, CFSG.Quasithin.permOfArr_u33Gens k⟩
  rw [hset, CFSG.GH74.KGroups.U33.J_eq] at e3
  exact ⟨e3⟩

end CFSG.ASVolI
