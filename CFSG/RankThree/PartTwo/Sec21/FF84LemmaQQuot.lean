module

public import CFSG.RankThree.PartTwo.Sec21.FF84S23
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF84

open CFSG CFSG.RankThree.PartTwo.Sec21
open CFSG.Assembly (InCatalog)

theorem lemmaQ_sylow_map {X : Type} [Group X] [Finite X] (P : Subgroup X)
    (hP : IsSylowOf 3 P ⊤) (hP9 : Nat.card P = 9) (hPO : P ⊓ pPrimeCore 3 X = ⊥) :
    IsSylowOf 3 (P.map (QuotientGroup.mk' (pPrimeCore 3 X))) ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hOn : (pPrimeCore 3 X).Normal := pPrimeCore_normal (p := 3) (G := X)
  have hOcop : Nat.Coprime 3 (Nat.card (pPrimeCore 3 X)) :=
    pPrimeCore_coprime_card (p := 3) (G := X)
  have hP3 : Nat.Coprime 3 P.index := by
    have := hP.2.2
    rwa [Subgroup.relIndex_top_right] at this
  have hPbar9 : Nat.card (P.map (QuotientGroup.mk' (pPrimeCore 3 X))) = 9 :=
    (lemmaQ_card_map (pPrimeCore 3 X) P hPO).trans hP9
  have hidx : Nat.card (pPrimeCore 3 X) * (P.map (QuotientGroup.mk' (pPrimeCore 3 X))).index =
      P.index := by
    have e1 := Subgroup.card_mul_index (pPrimeCore 3 X)
    have e2 := Subgroup.card_mul_index P
    have e3 := Subgroup.card_mul_index (P.map (QuotientGroup.mk' (pPrimeCore 3 X)))
    rw [hP9] at e2
    rw [hPbar9] at e3
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9 by norm_num)
    calc 9 * (Nat.card (pPrimeCore 3 X) *
          (P.map (QuotientGroup.mk' (pPrimeCore 3 X))).index)
        = Nat.card (pPrimeCore 3 X) * (9 * (P.map (QuotientGroup.mk' (pPrimeCore 3 X))).index) := by
          ring
      _ = Nat.card (pPrimeCore 3 X) * Nat.card (X ⧸ pPrimeCore 3 X) := by rw [e3]
      _ = Nat.card (pPrimeCore 3 X) * (pPrimeCore 3 X).index := rfl
      _ = Nat.card X := e1
      _ = 9 * P.index := e2.symm
  unfold IsSylowOf
  refine ⟨le_top, (IsPGroup.iff_card).2 ⟨2, hPbar9.trans (by norm_num)⟩, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hidx) hP3

theorem lemmaQ_quot_inf_bot (hKF1 : FF84KF1) (hKS : FF84KSOut) {X : Type} [Group X] [Finite X]
    (hX : KCore.KGroupNonab InCatalog X) (P A B : Subgroup X) (hP : IsSylowOf 3 P ⊤)
    (hP9 : Nat.card P = 9) (hA : A ≤ P) (hB : B ≤ P) (hA3 : Nat.card A = 3)
    (hB3 : Nat.card B = 3) (hAB : A ⊓ B = ⊥) (hsup : A ⊔ B = P)
    (hscA : IsStronglyClosedIn P (A : Set X)) (hscB : IsStronglyClosedIn P (B : Set X)) :
    Subgroup.normalClosure
        (((A.map (QuotientGroup.mk' (pPrimeCore 3 X)) : Subgroup (X ⧸ pPrimeCore 3 X)) :
          Set (X ⧸ pPrimeCore 3 X))) ⊓
      Subgroup.normalClosure
        (((B.map (QuotientGroup.mk' (pPrimeCore 3 X)) : Subgroup (X ⧸ pPrimeCore 3 X)) :
          Set (X ⧸ pPrimeCore 3 X))) = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set O : Subgroup X := pPrimeCore 3 X with hOdef
  have hOn : O.Normal := pPrimeCore_normal (p := 3) (G := X)
  have hOcop : Nat.Coprime 3 (Nat.card O) := pPrimeCore_coprime_card (p := 3) (G := X)
  set π : X →* X ⧸ O := QuotientGroup.mk' O with hπdef
  have hmk : ∀ a b : X, π a = π b ↔ a⁻¹ * b ∈ O := fun a b => QuotientGroup.eq
  have hπO : ∀ x ∈ O, π x = 1 := fun x hx => (QuotientGroup.eq_one_iff x).2 hx
  have hπker : ∀ x : X, π x = 1 → x ∈ O := fun x hx => (QuotientGroup.eq_one_iff x).1 hx
  obtain ⟨-, hPgrp, hP3'⟩ := hP
  have hP3 : Nat.Coprime 3 P.index := by rwa [Subgroup.relIndex_top_right] at hP3'
  have hAP : A ≤ P := hA
  have hBP : B ≤ P := hB
  have hPO : P ⊓ O = ⊥ := cfg_inf_eq_bot hPgrp hOcop
  have hKinf : ∀ K : Subgroup X, K ≤ P → K ⊓ O = ⊥ := fun K hKP =>
    eq_bot_iff.2 ((inf_le_inf hKP le_rfl).trans hPO.le)
  have hK' : KCore.KGroupNonab InCatalog (X ⧸ O) :=
    KCore.KGroupNonab.quotient CFSG.Assembly.inCatalog_isoInvariant hX O
  have hbot : pPrimeCore 3 (X ⧸ O) = ⊥ :=
    pPrimeCore_quotient_eq_bot (G := X) (p := 3) Nat.prime_three
  have hPbar9 : Nat.card (P.map π) = 9 := (lemmaQ_card_map O P hPO).trans hP9
  have hP1bar : Nat.card (A.map π) = 3 := (lemmaQ_card_map O A (hKinf A hAP)).trans hA3
  have hP2bar : Nat.card (B.map π) = 3 := (lemmaQ_card_map O B (hKinf B hBP)).trans hB3
  have hidx : Nat.card O * (P.map π).index = P.index := by
    have e1 := Subgroup.card_mul_index O
    have e2 := Subgroup.card_mul_index P
    have e3 := Subgroup.card_mul_index (P.map π)
    rw [hP9] at e2
    rw [hPbar9] at e3
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9 by norm_num)
    calc 9 * (Nat.card O * (P.map π).index) = Nat.card O * (9 * (P.map π).index) := by ring
      _ = Nat.card O * Nat.card (X ⧸ O) := by rw [e3]
      _ = Nat.card O * O.index := rfl
      _ = Nat.card X := e1
      _ = 9 * P.index := e2.symm
  have hPbarSyl : IsSylowOf 3 (P.map π) ⊤ := by
    unfold IsSylowOf
    refine ⟨le_top, (IsPGroup.iff_card).2 ⟨2, hPbar9.trans (by norm_num)⟩, ?_⟩
    rw [Subgroup.relIndex_top_right]
    exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hidx) hP3
  have hsc : ∀ Q : Subgroup X, IsStronglyClosedIn P (Q : Set X) →
      IsStronglyClosedIn (P.map π) ((Q.map π : Subgroup (X ⧸ O)) : Set (X ⧸ O)) := by
    intro Q hQsc
    obtain ⟨hQsub, hQcl⟩ := hQsc
    unfold IsStronglyClosedIn
    refine ⟨?_, ?_⟩
    · intro a ha
      have ha' : a ∈ Q.map π := ha
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 ha'
      exact Subgroup.mem_map_of_mem π (hQsub hy)
    · intro a ha g hg
      have ha' : a ∈ Q.map π := ha
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 ha'
      obtain ⟨g₀, rfl⟩ : ∃ g₀ : X, π g₀ = g := QuotientGroup.mk'_surjective O g
      obtain ⟨u, hu_def⟩ : ∃ u : X, u = g₀⁻¹ * y * g₀ := ⟨_, rfl⟩
      have hπu : π u ∈ P.map π := by
        rw [hu_def, map_mul, map_mul, map_inv]; exact hg
      obtain ⟨p, hp, hpu⟩ := Subgroup.mem_map.1 hπu
      have ho : p⁻¹ * u ∈ O := (hmk p u).1 hpu
      have huPO : u ∈ P ⊔ O := by
        rw [← mul_inv_cancel_left p u]
        exact Subgroup.mul_mem _ ((le_sup_left : P ≤ P ⊔ O) hp) ((le_sup_right : O ≤ P ⊔ O) ho)
      obtain ⟨k, hk⟩ := hPgrp ⟨y, hQsub hy⟩
      have hyk : y ^ (3 ^ k) = 1 := by simpa using congrArg Subtype.val hk
      have huk : u ^ (3 ^ k) = 1 := by
        rw [hu_def, show g₀⁻¹ * y * g₀ = g₀⁻¹ * y * (g₀⁻¹)⁻¹ by simp, conj_pow, hyk]
        simp
      have hzp : IsPGroup 3 (Subgroup.zpowers u) := by
        obtain ⟨j, -, hj⟩ :=
          (Nat.dvd_prime_pow Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one huk)
        exact (IsPGroup.iff_card).2 ⟨j, by rw [Nat.card_zpowers, hj]⟩
      obtain ⟨n, hnO, hnP⟩ := ff84r_conj_into O P (Subgroup.zpowers u) hOcop hPgrp hzp
        (Subgroup.zpowers_le.2 huPO)
      have hcut : n * u * n⁻¹ ∈ P := hnP u (Subgroup.mem_zpowers u)
      have hgP : (g₀ * n⁻¹)⁻¹ * y * (g₀ * n⁻¹) ∈ P := by
        have e : (g₀ * n⁻¹)⁻¹ * y * (g₀ * n⁻¹) = n * u * n⁻¹ := by
          rw [hu_def]; group
        rw [e]; exact hcut
      have hgQ : (g₀ * n⁻¹)⁻¹ * y * (g₀ * n⁻¹) ∈ Q := hQcl y hy (g₀ * n⁻¹) hgP
      have hfin := Subgroup.mem_map_of_mem π hgQ
      have heq : π ((g₀ * n⁻¹)⁻¹ * y * (g₀ * n⁻¹)) = (π g₀)⁻¹ * π y * π g₀ := by
        have hπn : π n = 1 := hπO n hnO
        simp [map_mul, map_inv, hπn]
      rw [heq] at hfin
      exact hfin
  have hbar_sup : A.map π ⊔ B.map π = P.map π := by
    rw [← Subgroup.map_sup, hsup]
  have hbar_inf : A.map π ⊓ B.map π = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨a, ha1, rfl⟩ := Subgroup.mem_map.1 hz1
    obtain ⟨b, hb2, hab⟩ := Subgroup.mem_map.1 hz2
    have hab' : a⁻¹ * b ∈ O := (hmk a b).1 hab.symm
    have hab2 : a⁻¹ * b ∈ P ⊓ O :=
      ⟨P.mul_mem (P.inv_mem (hAP ha1)) (hBP hb2), hab'⟩
    rw [hPO, Subgroup.mem_bot, inv_mul_eq_one] at hab2
    have haI : a ∈ A ⊓ B := ⟨ha1, by rw [hab2]; exact hb2⟩
    rw [hAB, Subgroup.mem_bot] at haI
    rw [haI, map_one]
  have hfinal := ff84_2_3_reduced_of hKF1 hKS (X ⧸ O) hK' hbot (P.map π) (A.map π) (B.map π)
    hPbarSyl hPbar9 hP1bar hP2bar hbar_sup hbar_inf (hsc A hscA) (hsc B hscB)
  exact hfinal

end CFSG.RankThree.PartTwo.Sec21.FF84
