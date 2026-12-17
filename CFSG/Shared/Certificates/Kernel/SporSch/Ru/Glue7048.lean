module

public import CFSG.Quasithin.Recognition.RuRank3J55DataInputs
import Certificates.Kernel.SporSch.Ru.Glue7048

namespace CertificateChecks.KernelSporSch.Glue7048

open Certificates in
open CFSG in
open CFSG.Quasithin in
open CFSG.Quasithin.RuRank3 in
open CFSG.Sporadic.Schreier.Tits in
open CFSG.Sporadic.RuSchreier in
open CFSG.Monster.B.Co2 in
open CFSG.Monster.B.Co2.Native in
open CFSG.Certificates in
open CFSG.Certificates.Native in
public theorem c7306 :
    (allLt 4060 fun x => (ruInD x && ruRowA ruTI1 x) ==
        (ruFLab[x]! == 2 || ruFLab[x]! == 6 || ruFLab[x]! == 7)) = true ∧
    labCount 4060 ruFLab 7 = 10 ∧ labCount 4060 ruFLab 6 = 80 ∧ labCount 4060 ruFLab 2 = 640 ∧
    ruFLab[2325]! = 7 ∧ ruFLab[149]! = 6 ∧ ruFLab[2]! = 2 ∧
    isInvA 4060 (ruTreeArr 2325) (ruTI 2325) = true ∧
    isInvA 4060 (ruTreeArr 149) (ruTI 149) = true ∧
    isInvA 4060 (ruTreeArr 2) (ruTI 2) = true ∧
    ruCommonCnt ruTI1 (ruTI 2325) = 217 ∧ ruCommonCnt ruTI1 (ruTI 149) = 345 ∧
    ruCommonCnt ruTI1 (ruTI 2) = 281 := by
  obtain ⟨-, -, c2, -, -, -, c6, c7⟩ := F7046.kCnt
  obtain ⟨l1, l2, l3⟩ := Ru7048.kL
  obtain ⟨k1, k2, k3⟩ := Ru7048.kC
  refine ⟨lab_ok, by rw [labCount_eq]; exact c7, by rw [labCount_eq]; exact c6,
    by rw [labCount_eq]; exact c2, by rw [Glue7046.flab_get (by norm_num)]; exact l1,
    by rw [Glue7046.flab_get (by norm_num)]; exact l2,
    by rw [Glue7046.flab_get (by norm_num)]; exact l3,
    Glue7045.isInv_tree (x := 2325) (by norm_num), Glue7045.isInv_tree (x := 149) (by norm_num),
    Glue7045.isInv_tree (x := 2) (by norm_num), by rw [common_eq (by norm_num)]; exact k1,
    by rw [common_eq (by norm_num)]; exact k2, by rw [common_eq (by norm_num)]; exact k3⟩

end CertificateChecks.KernelSporSch.Glue7048
