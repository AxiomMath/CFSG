module

public import CFSG.LocalAnalysis.ComponentInitial.SLTwoInvolution
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.GH74.Generic.BProg.B3

namespace S1IdentSl2

open CFSG Subgroup CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups

theorem not_sl2_dvd_5616 (q : ℕ) (hq5 : 5 ≤ q) : ¬ q * (q ^ 2 - 1) ∣ 5616 := by
  intro hdvd
  by_cases hq : q ≤ 17
  · interval_cases q <;> norm_num at hdvd
  · have h1 : 5814 ≤ q * (q ^ 2 - 1) :=
      calc 5814 = 18 * (18 ^ 2 - 1) := by norm_num
        _ ≤ q * (q ^ 2 - 1) := mul_sq_sub_one_mono (by omega)
    have h2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

theorem exists_quaternion_hom {G : Type} [Group G] {F : Type} [Field F] [Finite F]
    (hk : ringChar F ≠ 2) (ι : SL(2, F) →* G) (hι : Function.Injective ι) :
    ∃ τ : QuaternionGroup 2 →* G, Function.Injective τ := by
  obtain ⟨-, -, -, H, -, -, ⟨e⟩⟩ := sl2_exists_quaternion_subgroup hk
  exact ⟨ι.comp (H.subtype.comp e.toMonoidHom),
    hι.comp (H.subtype_injective.comp e.injective)⟩

end S1IdentSl2

end CFSG.GH74.Generic.BProg.B3
