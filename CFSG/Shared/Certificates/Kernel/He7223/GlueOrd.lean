module

public import CFSG.Quasithin.Vol2.KGFactC31HeElt
import Certificates.Kernel.He7223.GlueOrd

namespace CertificateChecks.KernelHe7223
open CFSG.KC.WordPts
open CFSG.KC.F2Mat
open CFSG.Quasithin.KGC31
open CFSG.Quasithin.KGC31.He
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.Sporadic.HeldB
set_option maxRecDepth 400000

public theorem card_nsGrp :
    Nat.card nsGrp = 138240 := by
  have ha : ∀ j, ![elt (nsW.getD 6 []), elt (nsW.getD 11 [])] j ∈ eNorm ebasis_E :=
    Fin.forall_fin_two.mpr nsGen_mem_eNorm
  have hR : nsGrp ≤ heAutGroup := by
    refine closure_le_heAut fun x hx => ?_
    rcases hx with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · fin_cases j
      · exact ⟨_, GW_letters2 0 (by norm_num), by rw [nsW_eq.1]; rfl⟩
      · exact ⟨_, GW_letters2 1 (by norm_num), by rw [nsW_eq.2]; rfl⟩
    · exact ⟨_, getD_letters eW_letters2 (by rw [eW_len]; exact i.2), rfl⟩
  have h := card_closure_of_recK ebasis_E _ ha (fun x hx hc => cent_E' (hR hx) hc)
    (G := gen NS) (fun j => by
      fin_cases j
      · exact eMat_E (ha 0) (congrArg elt nsW_eq.1) (GW_letters2 0 (by norm_num)) ch7223mNs0
      · exact eMat_E (ha 1) (congrArg elt nsW_eq.2) (GW_letters2 1 (by norm_num)) ch7223mNs1)
    (by norm_num) (by norm_num) ch7223ns_head ch7223ns_recs
  exact h.trans (by norm_num)

end CertificateChecks.KernelHe7223

namespace CertificateChecks.KernelHe7223
open CFSG.KC.WordPts
open CFSG.KC.F2Mat
open CFSG.Quasithin.KGC31
open CFSG.Quasithin.KGC31.He
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.Sporadic.HeldB
set_option maxRecDepth 400000

public theorem card_n7Grp :
    Nat.card n7Grp = 21504 := by
  have ha : ∀ j, ![elt (n7W.getD 3 []), elt (n7W.getD 9 [])] j ∈ eNorm ebasis_Q :=
    Fin.forall_fin_two.mpr n7Gen_mem_eNorm
  have hR : n7Grp ≤ heAutGroup := by
    refine closure_le_heAut fun x hx => ?_
    rcases hx with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · fin_cases j
      · exact ⟨_, GW_letters2 2 (by norm_num), by rw [n7W_eq.1]; rfl⟩
      · exact ⟨_, GW_letters2 3 (by norm_num), by rw [n7W_eq.2]; rfl⟩
    · exact ⟨_, getD_letters qW_letters2 (by rw [qW_len]; exact i.2), rfl⟩
  have h := card_closure_of_recK ebasis_Q _ ha (fun x hx hc => cent_Q' (hR hx) hc)
    (G := gen N7) (fun j => by
      fin_cases j
      · exact eMat_Q (ha 0) (congrArg elt n7W_eq.1) (GW_letters2 2 (by norm_num)) ch7223mN70
      · exact eMat_Q (ha 1) (congrArg elt n7W_eq.2) (GW_letters2 3 (by norm_num)) ch7223mN71)
    (by norm_num) (by norm_num) ch7223n7_head ch7223n7_recs
  exact h.trans (by norm_num)

end CertificateChecks.KernelHe7223
