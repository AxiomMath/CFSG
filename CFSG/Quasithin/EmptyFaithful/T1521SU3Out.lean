module

public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormRealization
public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherAntiunitaryTransport
public import CFSG.RankThree.PartOne.S11d.OutAbstract
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormRealization

public section

namespace CFSG.Quasithin.U31521

open Subgroup CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ComponentClassification.OuterAutomorphisms CFSG.RankThree.PartOne.OutStructure
open CFSG.Assembly.LowTwoRank

section PrimeForm

variable {f : ℕ} {K : Type} [Field K] {n : ℕ} (h : UnitaryFieldData 2 f K)

include h in
theorem isCyclic_ringAut_aux : IsCyclic (K ≃+* K) := by
  have := h.finite
  exact (card_ringAut_and_isCyclic Nat.prime_two K h.card).2

theorem isCyclic_map_outer_primeFormP_aux (hn : 3 ≤ n) (hq : ¬(n = 3 ∧ 2 ^ f = 2))
    {C : GL (Fin n) K} (hC : IsPrimeFormGram C)
    {B : Subgroup (MulAut (primeFormP h (C : Matrix (Fin n) (Fin n) K)))} (hB : IsPGroup 2 B) :
    IsCyclic (B.map (QuotientGroup.mk' (inner (primeFormP h (C : Matrix (Fin n) (Fin n) K))))) := by
  set P := primeFormP h (C : Matrix (Fin n) (Fin n) K)
  set F := primeFormFieldFactor h hC hn hq with hF
  have hker : F.ker = primeFormD h (C : Matrix (Fin n) (Fin n) K) :=
    ker_primeFormFieldFactor h hC hn hq
  have hinn : inner P ≤ F.ker := by
    rw [hker]
    exact inner_le_primeFormD_aux h _
  set Fbar : Outer P →* (K ≃+* K) := QuotientGroup.lift (inner P) F hinn with hFbar
  set I := B.map (QuotientGroup.mk' (inner P)) with hI
  have := isCyclic_ringAut_aux h
  refine isCyclic_of_injective (Fbar.comp I.subtype) ?_
  rw [injective_iff_map_eq_one]
  rintro ⟨x, hx⟩ hι
  obtain ⟨β, hβB, rfl⟩ := mem_map.1 hx
  have hFβ : F β = 1 := by
    have e : Fbar (QuotientGroup.mk' (inner P) β) = F β := QuotientGroup.lift_mk _ _ _
    rw [← e]
    exact hι
  have hβD : β ∈ primeFormD h (C : Matrix (Fin n) (Fin n) K) := by
    rw [← hker]
    exact hFβ
  obtain ⟨k, hk⟩ := hB ⟨β, hβB⟩
  have hβk : β ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    rwa [SubgroupClass.coe_pow, OneMemClass.coe_one] at this
  have hβi := SeitzReduction.UnitaryPilot.mem_inner_of_mem_primeFormD_of_pow h C hβD hβk
  apply Subtype.ext
  change QuotientGroup.mk' (inner P) β = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hβi

end PrimeForm

theorem cyclic_map_outer_of_isPGroup {X : Type} [Group X] {n : ℕ} (hn : 2 ≤ n)
    (hX : IsPSU 3 2 n X) {B : Subgroup (MulAut X)} (hB : IsPGroup 2 B) :
    IsCyclic (B.map (QuotientGroup.mk' (inner X))) := by
  obtain ⟨⟨hℓ, hm, hn3, hne⟩, K, _, _, hK, ⟨e⟩⟩ := hX
  have hU : UnitaryFieldData 2 n K := ⟨hℓ, hm, by rw [hK, ← pow_mul, mul_comm]⟩
  have hq : ¬(3 = 3 ∧ 2 ^ n = 2) := fun ⟨_, h2⟩ => by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  obtain ⟨⟨eT⟩, -⟩ := unitary_prime_form_full_semilinear_realization hU
    (isPrimeFormGram_one (n := 3)) (le_refl 3) hq
  have e' : X ≃* primeFormP hU ((1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) :=
    (e.trans (unitaryPSUEquiv hU (by omega)).symm).trans eT.symm
  exact SeitzReduction.UnitaryPilot.isCyclic_map_outer_of_mulEquiv e'
    (fun B' hB' => isCyclic_map_outer_primeFormP_aux hU (le_refl 3) hq isPrimeFormGram_one hB')
    B hB

end CFSG.Quasithin.U31521
