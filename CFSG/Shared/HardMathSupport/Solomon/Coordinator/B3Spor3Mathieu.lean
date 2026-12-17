module

public import CFSG.Blueprint.NativeSporadic
import CFSG.HardMathSupport.Solomon.Coordinator.B3Spor3Mathieu
import CFSG.HardMathSupport.Solomon.Coordinator.GFR2SporCard

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem kdh_m22_centralizer
    (s : ↥CFSG.Blueprint.NativeSporadic.M22) (hs : orderOf s = 3) :
    Nat.card ↥(Subgroup.centralizer ({s} : Set ↥CFSG.Blueprint.NativeSporadic.M22)) = 36 := by
  have hx : (s : Equiv.Perm (Fin 22)) ∈ CFSG.Blueprint.NativeSporadic.M22 := s.2
  have hx3 : orderOf (s : Equiv.Perm (Fin 22)) = 3 := by
    rw [Subgroup.orderOf_coe]
    exact hs
  obtain ⟨c, hc, hcard⟩ := CFSG.HardMathSupport.Solomon.Coordinator.B3S3.check_card_sound
    CFSG.HardMathSupport.Solomon.Coordinator.B3S3.m22S3Data
    CFSG.HardMathSupport.Solomon.Coordinator.rep_m22A
    CFSG.HardMathSupport.Solomon.Coordinator.rep_m22B
    Certificates.certificate13511.2.2.1 (s : Equiv.Perm (Fin 22)) hx hx3
  have h36 : ∀ c < CFSG.HardMathSupport.Solomon.Coordinator.B3S3.m22S3Data.cases.size,
      CFSG.HardMathSupport.Solomon.Coordinator.B3S3.m22S3Data.cases[c]!.card = 36 := by
    decide +kernel
  have key : Nat.card ↥((Subgroup.centralizer ({s} : Set ↥CFSG.Blueprint.NativeSporadic.M22)).map
      CFSG.Blueprint.NativeSporadic.M22.subtype) =
      Nat.card ↥(Subgroup.centralizer ({s} : Set ↥CFSG.Blueprint.NativeSporadic.M22)) :=
    Subgroup.card_map_of_injective CFSG.Blueprint.NativeSporadic.M22.subtype_injective
  rw [← key, CFSG.HardMathSupport.Solomon.Coordinator.map_centralizer_subtype]
  exact hcard.trans (h36 c hc)

end CFSG.LocalAnalysis.GLTheoremA
