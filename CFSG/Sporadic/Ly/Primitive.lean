module

public import CFSG.Sporadic.Ly.PrimitiveBase

public import CFSG.Sporadic.Ly.Action

public section

namespace CFSG.Sporadic.Ly

open CFSG.Sporadic.LySchreier CFSG.Sporadic.Ly.Omega MulAction
open Certificates.certificate3085 (lySeed)

theorem isPreprimitive :
    IsPreprimitive (J lySeed) (Fin 8835156) := by
  have := ly_certificate.2.2.2.2.2.1
  let f : orbit (J lySeed) opE →[J lySeed] Fin 8835156 :=
    { toFun := ptEquiv.symm
      map_smul' := fun g y => by
        change ptEquiv.symm (g • y) = g • ptEquiv.symm y
        rw [smul_def, Equiv.apply_symm_apply] }
  exact IsPreprimitive.of_surjective (f := f) ptEquiv.symm.surjective

theorem a_ne_one : a lySeed ≠ 1 := by
  intro h
  have hc := card_closure_le lySeed (x := b lySeed) (by norm_num) (b_pow_five lySeed)
  rw [← h, closure_ab lySeed, Subgroup.card_top, ly_certificate.1] at hc
  omega

theorem b_ne_one : b lySeed ≠ 1 := by
  intro h
  have hc := card_closure_le lySeed (x := a lySeed) (n := 2) (by norm_num)
    (by rw [pow_two]; exact a_mul_self lySeed)
  have e : ({a lySeed, b lySeed} : Set (J lySeed)) = {1, a lySeed} := by
    rw [h, Set.pair_comm]
  rw [← e, closure_ab lySeed, Subgroup.card_top, ly_certificate.1] at hc
  omega

theorem orderOf_a : orderOf (a lySeed) = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact a_mul_self lySeed) a_ne_one

theorem orderOf_b : orderOf (b lySeed) = 5 :=
  orderOf_eq_prime (b_pow_five lySeed) b_ne_one

theorem orderOf_conj :
    orderOf (a lySeed * ((gConj lySeed)⁻¹ * b lySeed * gConj lySeed)) = 67 := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · apply mat_injective lySeed
    rw [LySchreier.mat_pow' lySeed, mat_conj lySeed, mX_pow lySeed, mat_one lySeed]
  · intro h
    have e : (gConj lySeed)⁻¹ * b lySeed * gConj lySeed = a lySeed := by
      calc (gConj lySeed)⁻¹ * b lySeed * gConj lySeed
          = (a lySeed)⁻¹ * (a lySeed * ((gConj lySeed)⁻¹ * b lySeed *
              gConj lySeed)) := by group
        _ = a lySeed := by rw [h, mul_one, LySchreier.a_inv' lySeed]
    have hb : b lySeed = gConj lySeed * a lySeed * (gConj lySeed)⁻¹ := by
      rw [← e]; group
    have h2 : b lySeed ^ 2 = 1 := by
      rw [hb, pow_two]
      calc gConj lySeed * a lySeed * (gConj lySeed)⁻¹ *
            (gConj lySeed * a lySeed * (gConj lySeed)⁻¹)
          = gConj lySeed * (a lySeed * a lySeed) * (gConj lySeed)⁻¹ := by group
        _ = 1 := by rw [a_mul_self lySeed, mul_one, mul_inv_cancel]
    apply b_ne_one
    have h5 := b_pow_five lySeed
    calc b lySeed = b lySeed ^ 5 * (b lySeed ^ 2)⁻¹ * (b lySeed ^ 2)⁻¹ := by group
      _ = 1 := by rw [h5, h2, inv_one, mul_one, mul_one]

theorem isSimpleGroup_J : IsSimpleGroup (J lySeed) := ly_certificate.2.1

theorem card_J : Nat.card (J lySeed) = 51765179004000000 :=
  ly_certificate.1

theorem isSimpleGroup_Ly :
    IsSimpleGroup Blueprint.NativeSporadic.Ly :=
  @MulEquiv.isSimpleGroup _ _ _ _ isSimpleGroup_J (lyEquivJ lySeed)

theorem card_Ly' :
    Nat.card Blueprint.NativeSporadic.Ly = 51765179004000000 := by
  rw [Nat.card_congr (lyEquivJ lySeed).toEquiv, card_J]

end CFSG.Sporadic.Ly

end

namespace CFSG.ComponentClassification.RankTwoSporadic.Ly
open Subgroup
open scoped commutatorElement
open CFSG.Sporadic.Ly
open Certificates.certificate3085 (lySeed)

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.H301B.LyA11.center_lyJ_eq_bot : center ↥(J lySeed) = ⊥ := by
  have : IsSimpleGroup ↥(J lySeed) := isSimpleGroup_J
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center ↥(J lySeed)) with h | h
  · exact h
  · exfalso
    let _ : CommGroup ↥(J lySeed) :=
      { (inferInstance : Group ↥(J lySeed)) with
        mul_comm := fun a b => mem_center_iff.mp (h ▸ mem_top b) a }
    have hp := IsSimpleGroup.prime_card (α := ↥(J lySeed))
    rw [CFSG.Sporadic.Ly.card_J] at hp
    exact absurd hp (by norm_num)

end CFSG.ComponentClassification.RankTwoSporadic.Ly

namespace CFSG.HardMathSupport.Foote.E27
open CFSG.Sporadic.Ly
open Subgroup
open Certificates.certificate3085 (lySeed)

public theorem factorization_J : (Nat.card (J lySeed)).factorization 3 = 7 := by
  rw [CFSG.Sporadic.Ly.card_J]
  have h : (51765179004000000 : ℕ) = 3 ^ 7 * (2 ^ 8 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67) := by norm_num
  rw [h, Nat.factorization_mul (by positivity) (by positivity), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

end CFSG.HardMathSupport.Foote.E27
