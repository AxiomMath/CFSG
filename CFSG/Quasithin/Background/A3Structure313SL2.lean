module

public import CFSG.LinearAlgebra.LinearGroups.Perfect
public import CFSG.LocalAnalysis.SectionRank.Ccomm.PrimeLinear
import CFSG.Adapters.StatedPSLTwo
public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Combinatorics.Additive.FreimanHom
import CFSG.Shared.LinearAlgebra.LinearGroups.Perfect

public section

namespace CFSG.Quasithin.A313

open Matrix CFSG.Assembly.LowTwoRank

theorem isQuasisimple_sl2 {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    CFSG.IsQuasisimple (SpecialLinearGroup (Fin 2) (ZMod r)) := by
  have := Fact.mk hr
  have hperf := isPerfect_sl2 hr h5
  have hsimple : IsSimpleGroup (SpecialLinearGroup (Fin 2) (ZMod r) ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod r))) := isSimple_psl2 hr h5
  refine ⟨hperf, hsimple, ?_⟩
  by_contra hcon
  push Not at hcon
  have hcomm : IsMulCommutative (SpecialLinearGroup (Fin 2) (ZMod r) ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod r))) := ⟨⟨fun a b => hcon a b⟩⟩
  exact Group.IsPerfect.not_isMulCommutative _ hcomm

theorem card_sl2 {r : ℕ} (hr : r.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod r)) = r * (r ^ 2 - 1) := by
  have := Fact.mk hr
  have hq : 1 < Fintype.card (ZMod r) := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    show Fintype.card (ZMod r) ^ 2 - Fintype.card (ZMod r) =
      Fintype.card (ZMod r) * (Fintype.card (ZMod r) - 1) by rw [Nat.mul_sub_one, sq],
    ← mul_assoc, Nat.mul_div_cancel _ (by omega), mul_comm, ZMod.card]

variable {X : Type} [Group X]

theorem IsSL2.isQuasisimple {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h : IsSL2 r X) :
    CFSG.IsQuasisimple X :=
  h.elim fun e => CFSG.LocalCores.isQuasisimple_of_mulEquiv e.symm (isQuasisimple_sl2 hr h5)

theorem IsSL2.card_eq {r : ℕ} (hr : r.Prime) (h : IsSL2 r X) :
    Nat.card X = r * (r ^ 2 - 1) :=
  h.elim fun e => by rw [Nat.card_congr e.toEquiv, card_sl2 hr]

theorem IsSL2.card_center {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h : IsSL2 r X) :
    Nat.card (Subgroup.center X) = 2 :=
  h.elim fun e => by
    rw [← card_center_sl2 hr hr2, ← Subgroup.map_center_eq e,
      Subgroup.card_map_of_injective e.injective]

theorem IsSL2.eq_of_isSL2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h1 : IsSL2 p X)
    (h2 : IsSL2 q X) : p = q := by
  have := IsSL2.card_eq hp h1
  rw [IsSL2.card_eq hq h2] at this
  exact (eq_of_mul_sq_sub_one_eq hq.one_lt.le hp.one_lt.le this).symm

theorem IsSL2.eq_bot_of_odd {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h : IsSL2 r X) {K : Subgroup X}
    [K.Normal] (hK : Odd (Nat.card K)) : K = ⊥ := by
  rcases CFSG.LocalCores.quasisimple_normal_subgroups (IsSL2.isQuasisimple hr h5 h)
    (N := K) inferInstance with htop | hle
  · exfalso
    have hcard : Nat.card K = Nat.card X := by rw [htop, Subgroup.card_top]
    rw [hcard, IsSL2.card_eq hr h] at hK
    have hr2 : ¬ 2 ∣ r := fun h2 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2
      omega
    have h3 : 2 ∣ r ^ 2 - 1 := by
      have hodd : Odd r := hr.odd_of_ne_two (by omega)
      have : Odd (r ^ 2) := hodd.pow
      have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
      rw [Nat.odd_iff] at this
      omega
    exact (Nat.not_even_iff_odd.mpr hK) (even_iff_two_dvd.mpr (Dvd.dvd.mul_left h3 r))
  · have hdvd : Nat.card K ∣ Nat.card (Subgroup.center X) := Subgroup.card_dvd_of_le hle
    rw [IsSL2.card_center hr (by omega) h] at hdvd
    have : Nat.card K = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact h1
      · rw [h2] at hK
        exact absurd hK (by decide)
    exact Subgroup.eq_bot_of_card_eq K this

theorem IsSL2.not_isSolvable {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h : IsSL2 r X) :
    ¬ Group.IsSolvable X := by
  have hq := IsSL2.isQuasisimple hr h5 h
  have : Group.IsPerfect X := hq.1
  have : Nontrivial X := CFSG.LocalCores.isQuasisimple_nontrivial hq
  exact Group.IsPerfect.not_isSolvable X

end CFSG.Quasithin.A313
