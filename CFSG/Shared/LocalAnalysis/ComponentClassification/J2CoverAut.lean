module

public import CFSG.LocalAnalysis.ComponentClassification.J2CoverAut
public import CFSG.Sporadic.SmallOddCore.Assembly

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp.Small.SP1

public theorem j2SmallAutModel :
    CFSG.Sporadic.SmallOddCore.AutModel CFSG.ComponentClassification.J2Cover.P
      CFSG.ComponentClassification.J2Cover.R where
  le := CFSG.ComponentClassification.J2Cover.P_le_R
  conj_mem x hx p hp :=
    (Subgroup.mem_normalizer_iff.1 (CFSG.ComponentClassification.J2Cover.R_le_normalizer hx) p).1
      hp
  surj α := by
    obtain ⟨r, hr⟩ := CFSG.ComponentClassification.J2Cover.rConj_bijective.2 α
    exact ⟨r, r.2, fun p => by rw [← hr, CFSG.ComponentClassification.J2Cover.rConj_apply]⟩
  inj x _ hc := by
    have hx : x ∈ Subgroup.centralizer
        (CFSG.ComponentClassification.J2Cover.P : Set (Equiv.Perm (Fin 315))) :=
      Subgroup.mem_centralizer_iff.2 fun p hp => (hc p hp).symm
    rw [CFSG.ComponentClassification.J2Cover.centralizer_P, Subgroup.mem_bot] at hx
    exact hx

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp.Small.SP1
