module

public import CFSG.RankThree.GF2n.Smith81.Sec1Fusion
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.RankThree.GF2n.Smith81

section LinearAlgebra

open Matrix

section RankOneTransvection

variable {K : Type*} [Field K] {n : ℕ}

theorem exists_dotProduct_row {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → K) →ₗ[K] K) :
    ∃ γ : ι → K, ∀ x, f x = γ ⬝ᵥ x := by
  refine ⟨fun i => f (fun j => if i = j then 1 else 0), fun x => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ f x]
  simp only [dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem exists_dotProduct_one {r : Fin n → K} (hr : r ≠ 0) : ∃ x : Fin n → K, r ⬝ᵥ x = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (funext h)
  exact ⟨(r i)⁻¹ • Pi.single i 1, by simp [dotProduct_smul, hi]⟩

end RankOneTransvection

end LinearAlgebra

section CosetLift

open Subgroup
open scoped Pointwise

variable {G : Type} [Group G]

theorem not_mem_of_inv_odd_normalizer {Q : Subgroup G} (hQ : IsPGroup 2 Q) {v e : G}
    (hvN : v ∈ Subgroup.normalizer (Q : Set G)) (hv : Odd (orderOf v)) (hv1 : orderOf v ≠ 1)
    (_he : e * e = 1) (hinv : e * v * e = v⁻¹) : e ∉ Q := by
  intro heQ
  have hvQ : ∀ q : G, q ∈ Q → v * q * v⁻¹ ∈ Q := fun q hq =>
    (Subgroup.mem_normalizer_iff.mp hvN q).mp hq
  have hw : v⁻¹ * v⁻¹ ∈ Q := by
    have e1 : v⁻¹ * v⁻¹ = e * (v * e * v⁻¹) := by
      have : e * v * e = v⁻¹ := hinv
      calc v⁻¹ * v⁻¹ = (e * v * e) * v⁻¹ := by rw [hinv]
        _ = e * (v * e * v⁻¹) := by group
    rw [e1]
    exact Q.mul_mem heQ (hvQ e heQ)
  have hodd : Odd (orderOf (v⁻¹ * v⁻¹)) := by
    have hd : orderOf (v⁻¹ * v⁻¹) ∣ orderOf v⁻¹ := by
      rw [← pow_two]
      exact orderOf_pow_dvd 2
    rw [orderOf_inv] at hd
    exact Odd.of_dvd_nat hv hd
  have h1 : v⁻¹ * v⁻¹ = 1 := Quasithin.F53Push.eq_one_of_odd_of_mem hQ hw hodd
  have hv2 : v ^ 2 = 1 := by
    have : (v⁻¹) ^ 2 = 1 := by rw [pow_two]; exact h1
    rwa [inv_pow, inv_eq_one] at this
  have hdvd : orderOf v ∣ 2 := orderOf_dvd_of_pow_eq_one hv2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact hv1 h
  · rw [h] at hv
    exact absurd hv (by decide)

end CosetLift

section Assembly

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Assembly.LowTwoRank
open scoped commutatorElement Pointwise Matrix
open CFSG.Open.StatedAPI
open CFSG.RankThree.GF2n.Stroth80

theorem exists_sit_of_isConj {G : Type} [Group G] {M Q Z : Subgroup G}
    (Hs : StrothHyp M Q Z) {z x : G} (hz : z ∈ Z) (hx : IsConj z x) (hxM : x ∈ M)
    (hxQ : x ∉ Q) :
    ∃ X : Subgroup G, Sit M Q Z X x := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hx
  refine ⟨conjSubgroup c Z, Hs, ⟨c, rfl⟩, ?_, ?_, hxM, hxQ⟩
  · rw [mem_conjSubgroup]
    have e : c⁻¹ * x * c = z := by rw [← hc]; group
    rw [e]
    exact hz
  · intro h1
    apply hxQ
    rw [h1]
    exact Subgroup.one_mem Q

end Assembly

end CFSG.RankThree.GF2n.Smith81
