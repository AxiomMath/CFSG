module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatM24Facts
import CFSG.Quasithin.Vol2.KGFactE64M24Base
import Certificates.Kernel.M24Dc.E64Final

namespace CertificateChecks.M24F
open CFSG.QuasithinUnique
open CFSG.QuasithinUnique.Ch1.SporLat
open CFSG.QuasithinUnique.Ch1.SporLat.M24
open CFSG.QuasithinUnique.K1.SporadicPerm
open CFSG.Open (pCoreOf)
set_option maxRecDepth 100000
variable (hM24Lat : M24Lat)

open CFSG.Quasithin.H13.KGInsp CFSG.Quasithin.H13.KGE64 in
omit hM24Lat in
public theorem e64 : M24E64Fact := by
  intro hM24Lat j hj
  have hj13 : j < 13 := by omega
  have hjJ : j < (m24Ctx hM24Lat).J := by rw [m24_J hM24Lat]; exact hj13
  have hodd : (m24Ctx hM24Lat).D.Om[j]!.lbl.size % 2 = 1 := by
    change m24LatK.Om[j]!.lbl.size % 2 = 1
    rw [m24_Om_size hM24Lat j hj13]
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  have h49 : ¬ 49 ∣ Nat.card ((m24Ctx hM24Lat).Y j) := by
    rw [m24_member_card hM24Lat j hj13]
    rcases hj with rfl | rfl | rfl | rfl <;> decide
  have hLt : (m24LatK.sTabs ++ m24LatK.mt[j]!).toArray =
      (genTabs 24 ((m24Ctx hM24Lat).sg ++ (m24Ctx hM24Lat).gens j)).toArray := by
    rw [(m24Ctx hM24Lat).Y_letters hjJ]
    rfl
  have hB : ∀ b ∈ List.range 24, b < 24 := fun b hb => List.mem_range.mp hb
  have hcert : m24E64K := CFSG.KD.M24Dc.e64K
  unfold m24E64K at hcert
  have ho2 := m24_o2_card hM24Lat j hj13
  rcases hj with rfl | rfl | rfl | rfl
  · refine member_ok_of_check (m24Ctx hM24Lat) hjJ hodd h49 hB base_of_faithful _ (fun x hx => hx)
      _ (by rw [hLt, genTabs_size]) (by rw [hLt]; exact genTabs_hel _) m24E64Y1 m24E64O1
      (by rw [ho2]; rfl) hcert.1
  · refine member_ok_of_check (m24Ctx hM24Lat) hjJ hodd h49 hB base_of_faithful _ (fun x hx => hx)
      _ (by rw [hLt, genTabs_size]) (by rw [hLt]; exact genTabs_hel _) m24E64Y2 m24E64O2
      (by rw [ho2]; rfl) hcert.2.1
  · refine member_ok_of_check (m24Ctx hM24Lat) hjJ hodd h49 hB base_of_faithful _ (fun x hx => hx)
      _ (by rw [hLt, genTabs_size]) (by rw [hLt]; exact genTabs_hel _) m24E64Y4 m24E64O4
      (by rw [ho2]; rfl) hcert.2.2.1
  · refine member_ok_of_check (m24Ctx hM24Lat) hjJ hodd h49 hB base_of_faithful _ (fun x hx => hx)
      _ (by rw [hLt, genTabs_size]) (by rw [hLt]; exact genTabs_hel _) m24E64Y6 m24E64O6
      (by rw [ho2]; rfl) hcert.2.2.2

end CertificateChecks.M24F
