
module

public import Certificates.Kernel.Ly3085.DischargeBase

public import Certificates.Kernel.Ly3085.Squeeze

public noncomputable section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.Ly.Omega CFSG.KS.LyOm CFSG.KC.LyOm CFSG.KC.LL
open CertificateChecks.KernelSporSch CFSG.Sporadic.He.Native
open Matrix MulAction

theorem lyt_mem_lyH
    (hLySeed : LySeed) :
    lyt hLySeed ∈ lyH hLySeed := by
  have := hLySeed
  rw [← (F1 hLySeed).1]
  exact lyt_fix hLySeed

theorem card_centralizer_t
    (hLySeed : LySeed) :
    Nat.card (Subgroup.centralizer ({⟨lyt hLySeed, lyt_mem_lyH hLySeed⟩} : Set (lyH hLySeed))) ≤ 14400 :=
  card_centralizer_t_le hLySeed (F1 hLySeed).2.1.le (lyt_mem_lyH hLySeed)

theorem card_centralizer_yB
    (hLySeed : LySeed) :
    Nat.card (Subgroup.centralizer ({⟨lyYB hLySeed, wordJ_mem hLySeed _⟩} : Set (lyH hLySeed))) ≤ 720 :=
  card_centralizer_yB_le hLySeed (F1 hLySeed).2.1.le (lyt_mem_lyH hLySeed)

end CertificateChecks.KernelLy.Omega

end
