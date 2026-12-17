module

import Certificates.Kernel.B45.C260394Fin
public import CFSG.Quasithin.Background.SmithB45ExcHSRuWit
public import CFSG.Sporadic.Schreier.RuDefs

public section

namespace CFSG.Quasithin.B45Exc.Ru

open CFSG.Quasithin.B45Exc.Tab CFSG.Sporadic.RuSchreier


theorem ru_syl_card_le (B : Subgroup (Equiv.Perm (Fin 4060))) (hBS : B ≤ ruS)
    (hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) (hsq : ∀ x ∈ B, x * x = 1)
    (h2A : ∀ x ∈ B, x ≠ 1 → (fixFinset x).card = 92) : Nat.card B ≤ 2 ^ 6 :=
  (CertificateChecks.KernelB45.C260394.ru_syl B hBS hcomm hsq h2A).1

theorem ru_syl_dbl (B : Subgroup (Equiv.Perm (Fin 4060))) (hBS : B ≤ ruS)
    (hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) (hsq : ∀ x ∈ B, x * x = 1)
    (h2A : ∀ x ∈ B, x ≠ 1 → (fixFinset x).card = 92)
    (hcard : Nat.card B = 2 ^ 5 ∨ Nat.card B = 2 ^ 6) :
    ∃ x₁ ∈ B, ∃ x₂ ∈ B, ∃ x₃ ∈ B, ∃ x₄ ∈ B, ∃ G ∈ ruP,
      (x₁ * (G * x₂ * G⁻¹) * x₃ * (G * x₄ * G⁻¹)) ^ 29 = 1 ∧
        x₁ * (G * x₂ * G⁻¹) * x₃ * (G * x₄ * G⁻¹) ≠ 1 :=
  (CertificateChecks.KernelB45.C260394.ru_syl B hBS hcomm hsq h2A).2 hcard

end CFSG.Quasithin.B45Exc.Ru
