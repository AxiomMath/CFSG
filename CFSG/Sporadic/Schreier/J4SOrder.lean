
module

public import CFSG.Sporadic.Schreier.J4SOrderBase1

public import CFSG.Sporadic.Schreier.J4SOrbitCheck
public import CFSG.Sporadic.Schreier.J4SChain
public import CFSG.Sporadic.J4
public import CFSG.Sporadic.Schreier.J4SNative
public import CFSG.Sporadic.Schreier.J4SCols
public import CFSG.Sporadic.Schreier.J4SOrbits
public meta import CFSG.Sporadic.Schreier.J4SOrbits
public import CFSG.Sporadic.J4.Local
import Certificates.Kernel.J4Count.HOrder
import CFSG.Shared.Certificates.Kernel.J4Hub.Card

public noncomputable section

namespace CFSG.Sporadic.J4Schreier

open CFSG.Sporadic.J4 CFSG.Sporadic.GLQ CFSG.SectionRank CFSG.SectionRank.Native
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native
open scoped Matrix

theorem card_H_le :
    Nat.card H ≤ 501397585920 := by
  rw [← J4Facts.cardHj j4Facts, ← CertificateChecks.KernelJ4Count.stabilizer_v_eq_Hj']
  exact Subgroup.card_le_of_le H_le_stabilizer_v

theorem N_sup_K :
    N ⊔ K = H := by
  refine le_antisymm (sup_le N_le_H K_le_H) fun h hh => ?_
  obtain ⟨n, hn, k, hk, rfl⟩ := CertificateChecks.KernelJ4Count.exists_mul_of_mem_H' hh
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hk)

end CFSG.Sporadic.J4Schreier

end

namespace CFSG.Quasithin.H13.NQCat

public theorem not_dvd_card_J4J_eleven
    : ¬ 11 ^ 4 ∣ Nat.card Sporadic.J4.J := by
  rw [CertificateChecks.KernelJ4Hub.card_J']
  norm_num

end CFSG.Quasithin.H13.NQCat
