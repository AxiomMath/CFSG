module

public import Certificates.Data.CFSGNative.MonsterB.PacketData
public import CFSG.Certificates.Kernel.BabyMonster.PktSound
public import CFSG.Certificates.Kernel.BabyMonster.PktShapeSound
public import CFSG.Certificates.Kernel.BabyMonster.PktBind.Check0
public import CFSG.Certificates.Kernel.BabyMonster.PktBind.Shape0
public import CFSG.Certificates.Kernel.BabyMonster.PktBind.Shape1
public import Certificates.Kernel.BabyMonster.ForallLt
import CFSG.Certificates.Kernel.Common.Harness
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import CFSG.Init.Data.List.Basic
import CFSG.Shared.Certificates.Kernel.BabyMonster.PktBind.Check0
import CFSG.Shared.Certificates.Kernel.BabyMonster.PktSound

public section

namespace CertificateChecks.KernelBM.PktShape

open CFSG.KC.YModel CFSG.KC.BM CFSG.KC.BM.Pkt

theorem shapes_ok : ∀ i < 48, shapeOK (lineOf CFSG.KD.PktBind.CH CFSG.KD.PktBind.S i) = true := by
  forall_lt_consts CFSG.KD.PktBind.shape 48

theorem packetRows_eq : CFSG.Monster.B.Native.packetRows () =
    ((List.range 48).map fun i => lineRows (lineOf CFSG.KD.PktBind.CH CFSG.KD.PktBind.S i)).toArray := by
  rw [CFSG.Monster.B.Native.packetRows, CFSG.KD.PktBind.eq]
  exact decodeRows_text Pkt.pieces_ok CFSG.KD.PktBind.lines CFSG.KD.PktBind.nlines Pkt.lines_ok

theorem packetShapeOK_true : CFSG.Monster.B.Native.packetShapeOK () = true := by
  unfold CFSG.Monster.B.Native.packetShapeOK
  rw [packetRows_eq, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem,
    List.size_toArray, List.length_map, List.length_range]
  refine ⟨rfl, fun g hg => ?_⟩
  rw [List.mem_toArray, List.mem_map] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := shape_rows (shapes_ok i (List.mem_range.1 hi))
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
  exact ⟨h1, fun r hr => h2 r (Array.mem_toList_iff.2 hr)⟩

theorem packetEntryCount_eq' : CFSG.Monster.B.Native.packetEntryCount () = 259183 := by
  unfold CFSG.Monster.B.Native.packetEntryCount
  rw [packetRows_eq, List.foldl_toArray' _ _ _ rfl, List.foldl_map]
  rw [← countOK_sound CFSG.KD.PktBind.count]
  refine CFSG.foldl_eq_of_mem _ _ (fun i hi n => ?_)
  rw [← Array.foldl_toList, foldl_size_add, rowsCount_lineRows (Pkt.lines_ok i (List.mem_range.1 hi))]

end CertificateChecks.KernelBM.PktShape

end
