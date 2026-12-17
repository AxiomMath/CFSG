module

public import Certificates.Data.Kernel.Co1Fus
public import CFSG.Certificates.Kernel.LocalCompF2DagSound
public import CFSG.LocalAnalysis.ComponentClassification.AS81Step18Co1Tests
import CFSG.Certificates.Kernel.SporSch.PairJ3FaithSound

public section

namespace CFSG.KC.F2Dag

open CFSG.KLie.CT CFSG.KC.Loop CFSG.KC.M1F2 CFSG.Sporadic.Co1Schreier.Native
open CFSG.ComponentClassification.AS81.Co1Fusion

set_option exponentiation.threshold 600

theorem fusCheckOf_of_K {A B T : Nat} {tR : Rows} {ws : List (List Int)} {E EI : List Nat}
    {ix ic p k : Nat} (hA : aR = unpackF 24 A) (hB : bR = unpackF 24 B)
    (hT : tR = unpackF 24 T) (hb : E.take 3 = [A, B, T]) (hd : dagK 24 3 ws E EI = true)
    (hk : fusK 24 T E ix ic p k = true) : fusCheckOf tR ws ix ic p k = true := by
  have hD : dag [aR, bR, tR] ws = (E.map (unpackF 24), EI.map (unpackF 24), true) := by
    have h := dagK_sound hd
    rw [hb] at h
    rw [hA, hB, hT]
    simpa only [List.map_cons, List.map_nil] using h
  simp only [fusK, SurjK.Pf.strictB_m] at hk
  unfold fusAt at hk
  simp only [SortTree.andB_true_iff, U45.notB45] at hk
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, ⟨k5, k6, k7⟩, ⟨k8, k9, k10⟩, e1, e2, e3, e4, e5, e6, e7⟩ := hk
  simp only [fusCheckOf, hD]
  rw [one_unpack, List.getD_map, List.getD_map, hT]
  simp only [pow_unpack, mul_unpack]
  rw [beq_unpack (canonF_lt k1) (canonF_lt k2), beq_unpack (canonF_lt k3) (canonF_lt k4),
    beq_unpack (canonF_lt k5) (canonF_lt k7), validRows_unpack, bne,
    beq_unpack (canonF_lt k6) (canonF_lt k7), beq_unpack (canonF_lt k8) (canonF_lt k7),
    beq_unpack (canonF_lt k9) (canonF_lt k7), validRows_unpack, bne,
    beq_unpack (canonF_lt k10) (canonF_lt k7), e1, e2, e3, e4, e5, e6, e7]
  rfl

end CFSG.KC.F2Dag

end
