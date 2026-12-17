module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Foundations.Basic

public section

namespace CFSG.RankThree.PartOne.KE6

open scoped Pointwise commutatorElement

theorem perfectResidual_map_eq {D Γ : Type*} [Group D] [Group Γ] (ψ : D →* Γ)
    (hψ : Function.Injective ψ) (P : Subgroup Γ) (hPr : P ≤ ψ.range) (hPp : ⁅P, P⁆ = P)
    (hD2 : ⁅⁅ψ.range, ψ.range⁆, ⁅ψ.range, ψ.range⁆⁆ ≤ P) :
    (CFSG.perfectResidual D).map ψ = P := by
  apply le_antisymm
  · refine le_trans (Subgroup.map_mono (?_ : CFSG.perfectResidual D ≤ Subgroup.derivedSeries D 2)) ?_
    · exact iInf_le _ 2
    · have h2 : (Subgroup.derivedSeries D 2).map ψ = ⁅⁅ψ.range, ψ.range⁆, ⁅ψ.range, ψ.range⁆⁆ := by
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.map_commutator,
          Subgroup.map_commutator, ← MonoidHom.range_eq_map]
      rw [h2]
      exact hD2
  · intro p hp
    obtain ⟨d, rfl⟩ := hPr hp
    refine ⟨d, ?_, rfl⟩
    set PD : Subgroup D := P.comap ψ with hPD
    have hmapPD : PD.map ψ = P := by
      rw [hPD, Subgroup.map_comap_eq]
      exact inf_of_le_right hPr
    have hPDperf : ⁅PD, PD⁆ = PD := by
      apply Subgroup.map_injective hψ
      rw [Subgroup.map_commutator, hmapPD, hPp]
    have hle : ∀ n, PD ≤ Subgroup.derivedSeries D n := by
      intro n
      induction n with
      | zero => exact le_top
      | succ n ih =>
        rw [Subgroup.derivedSeries_succ]
        calc PD = ⁅PD, PD⁆ := hPDperf.symm
          _ ≤ ⁅Subgroup.derivedSeries D n, Subgroup.derivedSeries D n⁆ := Subgroup.commutator_mono ih ih
    have hdPD : d ∈ PD := hp
    have hdr : d ∈ CFSG.perfectResidual D := by
      rw [CFSG.perfectResidual, Subgroup.mem_iInf]
      exact fun n => hle n hdPD
    exact hdr

theorem odd_card_of_conj {C Γ : Type*} [Group C] [Finite C] [Group Γ] (f : C →* Γ)
    (hf : Function.Injective f) (T : Subgroup Γ) (hT : Odd (Nat.card T))
    (S : Subgroup (MulAut C))
    (hS : ∀ η ∈ S, ∃ t ∈ T, ∀ d : C, f (η d) = t * f d * t⁻¹) : Odd (Nat.card S) := by
  classical
  by_contra hnodd
  have h2 : 2 ∣ Nat.card S := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hnodd)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨η, hη⟩ := exists_prime_orderOf_dvd_card' 2 h2
  obtain ⟨t, htT, ht⟩ := hS η η.2
  have hpow : ∀ k : ℕ, ∀ d : C, f (((η : MulAut C) ^ k) d) = t ^ k * f d * (t ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [pow_succ, MulAut.mul_apply, ih, ht d]
      group
  have hm : Odd (orderOf t) := by
    have h1 : orderOf (⟨t, htT⟩ : T) ∣ Nat.card T := orderOf_dvd_natCard _
    have h3 : orderOf (⟨t, htT⟩ : T) = orderOf t := by
      rw [← Subgroup.orderOf_coe]
    rw [h3] at h1
    exact Odd.of_dvd_nat hT h1
  have hη1 : (η : MulAut C) ^ (orderOf t) = 1 := by
    ext d
    apply hf
    rw [hpow, pow_orderOf_eq_one, one_mul, inv_one, mul_one]
    rfl
  have hord : orderOf (η : MulAut C) ∣ orderOf t := orderOf_dvd_of_pow_eq_one hη1
  have h4 : orderOf (η : MulAut C) = 2 := by
    rw [← Subgroup.orderOf_coe] at hη
    exact hη
  rw [h4] at hord
  exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hord)

end CFSG.RankThree.PartOne.KE6
