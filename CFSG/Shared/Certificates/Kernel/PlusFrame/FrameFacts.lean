module

public import CFSG.OddTranspositions.PartThree.Eleven.Plus.FrameCheck
import Certificates.Kernel.PlusFrame.FrameFacts

namespace CertificateChecks.KernelPlusFr
open CFSG.OddTranspositions.PartThree
open CFSG.OddTranspositions.PartThree.PlusFrame
set_option maxRecDepth 400000

public theorem frame : frameCheck () = true := by
  simp only [frameCheck, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨t0_ok, sub_ok⟩, mem_ok⟩, prod_ok⟩, card_ok⟩, even_ok⟩, alt_ok⟩, aut⟩, valid_ok⟩

end CertificateChecks.KernelPlusFr
