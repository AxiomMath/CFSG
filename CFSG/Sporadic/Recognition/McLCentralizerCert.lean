module

public import CFSG.Sporadic.Recognition.McLCentralizer
import Certificates.Kernel.McL.MooreFacts

public section

namespace CFSG.Sporadic.Recognition.McLCentralizer

open Subgroup

theorem mcl_involution_centralizer_alt8_of_certificate
    {T : Type*} [Group T] (hT : Nonempty (T ≃* CFSG.Blueprint.NativeSporadic.McL)) {t : T}
    (ht : orderOf t = 2) :
    Group.IsPerfect (centralizer ({t} : Set T)) ∧
    center (centralizer ({t} : Set T)) =
      zpowers (⟨t, self_mem_centralizer t⟩ : centralizer ({t} : Set T)) ∧
    Nonempty (centralizer ({t} : Set T) ⧸
      zpowers (⟨t, self_mem_centralizer t⟩ : centralizer ({t} : Set T)) ≃*
        alternatingGroup (Fin 8)) :=
  mcl_involution_centralizer_alt8 CertificateChecks.KernelMcL.Moore.moore_ok CertificateChecks.KernelMcL.Moore.lift_ok hT ht

end CFSG.Sporadic.Recognition.McLCentralizer
