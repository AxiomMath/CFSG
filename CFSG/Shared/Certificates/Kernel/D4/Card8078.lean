module

public import CFSG.Quasithin.Recognition.CertTrialityModel
import Certificates.Kernel.D4.Card8078

namespace CertificateChecks.KernelD4
open CFSG.Quasithin
open CFSG.RankThree.PartTwo.Sec4.Item434D42
open scoped LinearAlgebra.Projectivization Matrix

public theorem card8078 : Nat.card trialityGroup8 = 211341312 := by
  have hinj : Function.Injective (d4Rho : lineGroup →* Equiv.Perm (Fin 2457)) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    exact (Subgroup.mem_bot).2 (eq_one_of_d4Rho_eq_one g hg)
  have h1 : Nat.card lineGroup = Nat.card d4Rho.range :=
    Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  rw [← lineGroup_eq, h1, d4Rho_range, card_d4P]

end CertificateChecks.KernelD4
