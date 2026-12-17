module

public import CFSG.Quasithin.Vol2.KGFactSporLatInputs
public import CFSG.Quasithin.Vol2.KGFactAutSylowSpor
public import CFSG.Quasithin.Background.HSporLatMathieu
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatExport
import Certificates.Kernel.M23Dc.O2

public section

namespace CFSG.Quasithin.H13.KGSporLat

open CFSG.QuasithinUnique CFSG.QuasithinUnique.Ch1.SporLat CFSG.Quasithin.H.MathieuLat
open CFSG.Sporadic.Schreier (m23_card)
open CFSG.Open (pCoreOf)

end CFSG.Quasithin.H13.KGSporLat

namespace CFSG.Quasithin.H13.KGAutSyl

open CFSG.QuasithinUnique CFSG.ComponentClassification.OuterAutomorphisms

open CFSG.Blueprint.NativeSporadic in
theorem factAutSylowM23_holds :
    FactAutSylowM23 := by
  intro Q _ _ hQ
  obtain ⟨e⟩ := hQ
  have : Finite (Carrier .M23) := Finite.of_equiv Q e.toEquiv
  have : IsSimpleGroup (Carrier .M23) := CFSG.Sporadic.Mathieu.fam_m23_simplicity.2.2
  have hcard : Nat.card (Carrier .M23) = 10200960 := CFSG.Sporadic.Schreier.m23_card
  have hf : (Nat.card (Carrier .M23)).factorization 2 = 7 := by
    rw [hcard, show (10200960 : ℕ) = 2 ^ 7 * 79695 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.factorization_pow, smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 79695)]
    simp
  obtain ⟨hex, hZ⟩ := exists_selfNormalizing_of_rows (Q := Carrier .M23) KGSporLat.m23Mems
    (by rw [hf]; norm_num) (by rw [hf, hcard]; norm_num) (by rw [hf]; decide)
    (fun T Y hT hTY => KD.M23Dc.m23K_overgroups ⟨MulEquiv.refl _⟩ hT hTY)
  exact autSylowSelfNorm_of_equiv e hZ hex
    (card_outer_le_two_of_inner CFSG.QuasithinUnique.Ch1.m23_all_inner)

end CFSG.Quasithin.H13.KGAutSyl
