module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.UniquenessCase.UCFront12
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22.F12 (jOf)

variable {G : Type} [Group G] [Finite G]

namespace P22s

end P22s

open P22s

theorem uc22p22s_centralizer_pCore_sup_le {M N Ni S : Subgroup G}
    (hQ : M ⊓ centralizer (CFSG.Open.pCoreOf 2 M : Set G) ≤ CFSG.Open.pCoreOf 2 M)
    (hNM : N ≤ M) (hN : M ≤ normalizer (N : Set G)) (hNiN : Ni ≤ N)
    (hQN : CFSG.Open.pCoreOf 2 M ⊓ N ≤ Ni) (hS : IsPGroup 2 S) (hSM : S ≤ M)
    (hSNi : S ≤ normalizer (Ni : Set G)) :
    (Ni ⊔ S) ⊓ centralizer (CFSG.Open.pCoreOf 2 (Ni ⊔ S) : Set G) ≤ CFSG.Open.pCoreOf 2 (Ni ⊔ S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Q : Subgroup G := CFSG.Open.pCoreOf 2 M with hQdef
  set H : Subgroup G := Ni ⊔ S with hHdef
  set P : Subgroup G := CFSG.Open.pCoreOf 2 H with hPdef
  have hQ2 : IsPGroup 2 Q := CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 M
  have hMQ : M ≤ normalizer (Q : Set G) := CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 M
  have hHP : H ≤ normalizer (P : Set G) := CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H
  have hNiM : Ni ≤ M := hNiN.trans hNM
  have hHM : H ≤ M := sup_le hNiM hSM
  have hHNi : H ≤ normalizer (Ni : Set G) := sup_le Subgroup.le_normalizer hSNi
  have h1 : Q ⊓ Ni ≤ P :=
    CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 (inf_le_right.trans le_sup_left)
      (fun h hh => WeakClosure81.seven_twelve_root_mem_normalizer_inf (hMQ (hHM hh)) (hHNi hh)) (hQ2.to_le inf_le_left)
  have h2 : IsPGroup 2 ↥(H ⊓ centralizer (P : Set G)) := by
    rintro ⟨x, hxH, hxC⟩
    obtain ⟨e, r, hr, hor⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
    set y : G := x ^ (2 ^ e) with hydef
    have hyr : y ^ r = 1 := by rw [hydef, ← pow_mul, ← hor, pow_orderOf_eq_one]
    have hyH : y ∈ H := pow_mem hxH _
    have hyC : y ∈ centralizer (P : Set G) := pow_mem hxC _
    have hyNi : y ∈ Ni := by
      obtain ⟨j, hj⟩ := exists_two_pow_mem_of_mem_sup hS hSNi hyH
      have hcop : (2 ^ j).gcd (orderOf y) = 1 := by
        have hdvd : orderOf y ∣ r := orderOf_dvd_of_pow_eq_one hyr
        have : Nat.Coprime (2 ^ j) r :=
          Nat.Coprime.pow_left j ((Nat.coprime_two_left).2 hr)
        exact Nat.Coprime.coprime_dvd_right hdvd this
      have hmem : y ∈ zpowers (y ^ (2 ^ j)) := mem_zpowers_pow_iff.2 hcop
      exact (zpowers_le.2 hj) hmem
    have hyM : y ∈ M := hHM hyH
    have hyN : y ∈ N := hNiN hyNi
    have hyQ : ∀ q ∈ Q, y * q * y⁻¹ = q := by
      intro q hq
      have hcQ : y * q * y⁻¹ * q⁻¹ ∈ Q :=
        Q.mul_mem ((mem_normalizer_iff.1 (hMQ hyM) q).1 hq) (Q.inv_mem hq)
      have hqM : q ∈ M := CFSG.LieType.BorelTits.pCoreOf_le 2 M hq
      have hcN : y * q * y⁻¹ * q⁻¹ ∈ N := by
        have h' : q * y⁻¹ * q⁻¹ ∈ N := (mem_normalizer_iff.1 (hN hqM) y⁻¹).1 (N.inv_mem hyN)
        have := N.mul_mem hyN h'
        simpa [mul_assoc] using this
      have hcP : y * q * y⁻¹ * q⁻¹ ∈ P := h1 ⟨hcQ, hQN ⟨hcQ, hcN⟩⟩
      have hcomm := (mem_centralizer_iff.1 hyC) _ hcP
      have hc2 : ∃ b : ℕ, (y * q * y⁻¹ * q⁻¹) ^ (2 ^ b) = 1 := by
        obtain ⟨b, hb⟩ := hQ2 ⟨_, hcQ⟩
        exact ⟨b, by simpa using congrArg Subtype.val hb⟩
      exact conj_eq_of_commute_commutator hr hyr hc2 hcomm.symm
    have hyCQ : y ∈ centralizer (Q : Set G) := by
      rw [mem_centralizer_iff]
      intro q hq
      have := hyQ q hq
      calc q * y = (y * q * y⁻¹) * y := by rw [this]
        _ = y * q := by group
    have hyQ' : y ∈ Q := hQ ⟨hyM, hyCQ⟩
    obtain ⟨b, hb⟩ := hQ2 ⟨y, hyQ'⟩
    have hb' : y ^ (2 ^ b) = 1 := by simpa using congrArg Subtype.val hb
    have hcop : Nat.Coprime r (2 ^ b) :=
      Nat.Coprime.pow_right b ((Nat.coprime_two_right).2 hr)
    have hy1 : y = 1 := orderOf_eq_one_iff.1
      (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hyr) (orderOf_dvd_of_pow_eq_one hb'))
    refine ⟨e, ?_⟩
    ext
    simp [← hydef, hy1]
  refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left
    (fun h hh => WeakClosure81.seven_twelve_root_mem_normalizer_inf (Subgroup.le_normalizer hh)
      (mem_normalizer_centralizer_of_mem_normalizer (hHP hh))) h2

end CFSG.LocalAnalysis.UniquenessCase.UC22
