module

public import CFSG.LocalAnalysis.GLTheoremA.S10.CatDistinct
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.HardMathSupport.Solomon.Coordinator.I1420 (lieOrderFormula)
open CFSG.ComponentClassification.CatLeaf (lieOrderNumerator lieOrderDivisor)

namespace CatDistinct

private theorem orderTwistedA_two_ge {c : ℕ} (hc : 5 ≤ c) : 126000 ≤ orderTwistedA 2 c := by
  have hg : orderTwistedA 2 c * Nat.gcd (2 + 1) (c + 1) =
      c ^ 3 * ((c ^ 2 - 1) * (c ^ 3 + 1)) := by
    have h := (gcd_dvd_twP (r := 2) (Q := c) (by norm_num) (by omega)).mul_left (c ^ 3)
    rw [twP_two] at h
    rw [orderTwistedA_eq, twP_two, show 2 * (2 + 1) / 2 = 3 from rfl]
    exact Nat.div_mul_cancel h
  have hg3 : Nat.gcd (2 + 1) (c + 1) ≤ 3 := Nat.gcd_le_left _ (by norm_num)
  have h1 : 5 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
  have h2 : 5 ^ 2 - 1 ≤ c ^ 2 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hc 2) 1
  have h3 : 5 ^ 3 + 1 ≤ c ^ 3 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left hc 3) 1
  have hX : 126000 * 3 ≤ c ^ 3 * ((c ^ 2 - 1) * (c ^ 3 + 1)) := by
    have := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    norm_num at this ⊢
    exact this
  have hmul : c ^ 3 * ((c ^ 2 - 1) * (c ^ 3 + 1)) ≤ orderTwistedA 2 c * 3 := by
    rw [← hg]
    exact Nat.mul_le_mul_left _ hg3
  omega

theorem field_g2_exc (hc : Ctx) (S : Type) [Group S] [Finite S] (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid) (hq2 : q.p = 2)
    (e : S ≃* (TauCeti.CFSGIndex.lie ⟨.G2 q, hv⟩).Group) (h2 : catalogIs S excIndex) : False := by
  have h3 : 3 ≤ q.card := by
    have h := ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
    simpa only [TauCeti.LieTypeIndex.inStandardRange_iff] using h
  have hcard : Nat.card S = orderG2 q.card := hc.bridge ⟨.G2 q, hv⟩ S ⟨e⟩
  have hbig : 4245696 ≤ Nat.card S := by
    rw [hcard]
    exact orderG2_ge h3
  have hqc : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hq2]
  have hcharq : (TauCeti.LieTypeIndex.G2 q).characteristic = 2 := by
    rw [TauCeti.LieTypeIndex.characteristic_G2, hq2]
  obtain ⟨i, hi, ⟨f⟩⟩ := h2
  cases i with
  | cyclic p hp => simp [excIndex] at hi
  | alternating n hn =>
    simp only [excIndex] at hi
    rw [card_alternating_of_iso hn f] at hbig
    rcases hi with rfl | rfl <;> revert hbig <;> decide
  | sporadic s =>
    simp only [excIndex] at hi
    subst hi
    have : Nat.card S = 443520 := by
      rw [Nat.card_congr f.toEquiv]
      exact hc.m22
    omega
  | lie idx =>
    obtain ⟨d, hv'⟩ := idx
    cases d with
    | A r q' =>
      rcases r with _ | _ | _ | r <;> simp [excIndex] at hi
      by_cases hq' : q'.p = 2
      · have hcard' : Nat.card S = orderA 2 q'.card := hc.bridge ⟨.A 2 q', hv'⟩ S ⟨f⟩
        have hqc' : q'.card = 2 ^ q'.exponent := by
          rw [TauCeti.PrimePower.card_def, hq']
        rw [hqc'] at hcard'
        rw [hqc] at hcard
        exact g2_ne_A2 q.exponent_pos q'.exponent_pos (hcard.symm.trans hcard')
      · have hadm' : StatedLieAdmissible .PSL 3 q'.p q'.exponent :=
          ⟨q'.prime_p, q'.exponent_pos, by norm_num, by simp, by simp⟩
        refine xc hc (t' := .PSL) (n' := 3) (by simp) hadm' hq' ?_ ⟨.G2 q, hv⟩ hcharq e
        refine hM'_of_card hadm' ?_
        rw [hc.bridge ⟨.A 2 q', hv'⟩ S ⟨f⟩]
        simp [lieOrderFormula, orderA, lieOrderNumerator, lieOrderDivisor,
          TauCeti.PrimePower.card_def]
    | twistedA r q' =>
      rcases r with _ | _ | _ | r <;> simp [excIndex] at hi
      by_cases hq' : q'.p = 2
      · have hcard' : Nat.card S = orderTwistedA 2 q'.card :=
          hc.bridge ⟨.twistedA 2 q', hv'⟩ S ⟨f⟩
        have hqc' : q'.card = 2 ^ q'.exponent := by
          rw [TauCeti.PrimePower.card_def, hq']
        rw [hqc'] at hcard'
        rw [hqc] at hcard
        exact g2_ne_U3 q.exponent_pos q'.exponent_pos (hcard.symm.trans hcard')
      · have h3' : 3 ≤ q'.card :=
          ((TauCeti.LieTypeIndex.inStandardRange_iff _).mp
            ((TauCeti.LieTypeIndex.valid_iff _).mp hv').1).2 rfl
        have hadm' : StatedLieAdmissible .PSU 3 q'.p q'.exponent := by
          refine ⟨q'.prime_p, q'.exponent_pos, le_rfl, ?_⟩
          intro hh
          have : q'.p ^ q'.exponent = 2 := (Prod.mk.inj hh).2
          have h3'' : 3 ≤ q'.p ^ q'.exponent := by
            rwa [TauCeti.PrimePower.card_def] at h3'
          omega
        refine xc hc (t' := .PSU) (n' := 3) (by simp) hadm' hq' ?_ ⟨.G2 q, hv⟩ hcharq e
        refine hM'_of_card hadm' ?_
        rw [hc.bridge ⟨.twistedA 2 q', hv'⟩ S ⟨f⟩]
        simp [lieOrderFormula, orderTwistedA, lieOrderNumerator, lieOrderDivisor,
          TauCeti.PrimePower.card_def]
    | _ => simp [excIndex] at hi

theorem field_u33_exc (hc : Ctx) (S : Type) [Group S] [Finite S] (h1 : catalogIs S isU33)
    (h2 : catalogIs S excIndex) : False := by
  have hcard : Nat.card S = 6048 := card_isU33 hc.bridge h1
  obtain ⟨i, hi, ⟨f⟩⟩ := h2
  cases i with
  | cyclic p hp => simp [excIndex] at hi
  | alternating n hn =>
    simp only [excIndex] at hi
    rw [card_alternating_of_iso hn f] at hcard
    rcases hi with rfl | rfl <;> revert hcard <;> decide
  | sporadic s =>
    simp only [excIndex] at hi
    subst hi
    have : Nat.card S = 443520 := by
      rw [Nat.card_congr f.toEquiv]
      exact hc.m22
    omega
  | lie idx =>
    obtain ⟨d, hv'⟩ := idx
    cases d with
    | A r q' =>
      rcases r with _ | _ | _ | r <;> simp [excIndex] at hi
      have h4 : 4 ≤ q'.card := by
        rw [TauCeti.PrimePower.card_def]
        omega
      have hcard' : Nat.card S = orderA 2 q'.card := hc.bridge ⟨.A 2 q', hv'⟩ S ⟨f⟩
      have hge := orderA_two_ge_20160 h4
      omega
    | twistedA r q' =>
      rcases r with _ | _ | _ | r <;> simp [excIndex] at hi
      have h5 : 5 ≤ q'.card := by
        have h3 : 3 ≤ q'.card :=
          ((TauCeti.LieTypeIndex.inStandardRange_iff _).mp
            ((TauCeti.LieTypeIndex.valid_iff _).mp hv').1).2 rfl
        rw [TauCeti.PrimePower.card_def] at h3 ⊢
        omega
      have hcard' : Nat.card S = orderTwistedA 2 q'.card :=
        hc.bridge ⟨.twistedA 2 q', hv'⟩ S ⟨f⟩
      have hge := orderTwistedA_two_ge h5
      omega
    | _ => simp [excIndex] at hi

end CatDistinct

end CFSG.LocalAnalysis.GLTheoremA
