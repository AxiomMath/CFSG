module

public import CFSG.Sporadic.J4.QT2LocX0Native
import Certificates.Kernel.J4Q.C4027I

namespace CertificateChecks.KernelJ4Q
open CFSG.KC.J4Q
open CFSG.KD.J4Q
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT2
set_option maxRecDepth 400000

public theorem x0invs_ok : chkX0Invs = true := by
  obtain ⟨-, -, hwf⟩ := x0Orb_ok
  obtain ⟨-, hmT, hwT⟩ := x0ConjT_ok
  obtain ⟨-, hmZ, hwZ⟩ := x0ConjZ_ok
  have hf := invs_filter
  unfold chkX0Invs x0Invs
  rw [Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.2 fun y hy => ?_⟩
  · have hl := congrArg List.length hf
    rw [List.length_map, List.length_map] at hl
    rw [hl]
    exact xinv_len
  · have hyl := List.mem_map_of_mem (f := encR) hy
    rw [hf] at hyl
    obtain ⟨k, hk, hkk⟩ := List.mem_map.1 hyl
    have hc := List.all_eq_true.1 xinvc_chk k hk
    rw [orB_eq'', Bool.or_eq_true, hkk] at hc
    have hwy := hwf y (List.mem_filter.1 hy).1
    rw [Bool.or_eq_true]
    rcases hc with hc | hc
    · exact Or.inl (mem_conj_any hmT hwT ct_eq hwy (inLK_mem hc))
    · exact Or.inr (mem_conj_any hmZ hwZ cz_eq hwy (inLK_mem hc))

end CertificateChecks.KernelJ4Q
