
module


public import Certificates.Certificate1021
public import CFSG.Assembly.Defs

public section

namespace CFSG.Sporadic.Th

theorem th_kernel_facts :
    Kernel.KernelFacts :=
  Certificates.certificate1021.facts

theorem card_nativeTh_kernel :
    Nat.card Blueprint.NativeSporadic.Th = 90745943887872000 := by
  rw [Nat.card_congr thEquivJ.toEquiv]
  exact Kernel.card_J_eq th_kernel_facts

theorem y_cube_kernel :
    yJ ^ 3 = 1 :=
  Certificates.certificate1021.y_cube

theorem centralizer_a_eq_M_kernel :
    Subgroup.centralizer ({a} : Set J) = Max3.M :=
  Certificates.certificate1021.cent_a

theorem exists_cent7_kernel :
    ∃ z : J, orderOf z = 7 ∧ Nat.card (Subgroup.centralizer ({z} : Set J)) ≤ 1176 :=
  Certificates.certificate1021.cent7

theorem exists_cent5_kernel :
    ∃ x : J, orderOf x = 5 ∧ Nat.card (Subgroup.centralizer ({x} : Set J)) ≤ 3000 :=
  Certificates.certificate1021.cent5

end CFSG.Sporadic.Th

end

namespace CFSG.Sporadic.Bridge.Th
open CFSG.Sporadic.Th

public theorem _root_.CFSG.Sporadic.Th.Max3.natCard_J :
    Nat.card J = 90745943887872000 := CFSG.Sporadic.Th.Kernel.card_J_eq th_kernel_facts

end CFSG.Sporadic.Bridge.Th

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThLocal

public theorem factorization_J :
    (Nat.card CFSG.Sporadic.Th.J).factorization 3 = 10 := by
  rw [CFSG.Sporadic.Th.Max3.natCard_J,
    show (90745943887872000 : ℕ) = 3 ^ 10 * 1536790528000 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply, Nat.factorization_pow,
    smul_apply, Nat.Prime.factorization_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rfl

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThLocal
