module

public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Split
public import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog5CovL4U4O8
public import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog7U4Lift
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Anti
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Split
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public noncomputable section

namespace CFSG.ComponentClassification.GSThmB.Cov

open CFSG Subgroup Matrix CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag CFSG.ComponentClassification.CatalogueBUnitaryB
open CFSG.LinearGroups CFSG.ComponentClassification.RestrictedStd
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.GSThmB.Catalog7L4EU
open CFSG.ComponentClassification.OddClassSelector
open CFSG.ComponentClassification.CatFactsL4U4.UnitaryOut (uStar)

section Anti

variable {p f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

end Anti

theorem cf23L4U4O8Comp_psu4_holds {N : Type} [Group N] [Finite N] {p f : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hf : 1 ≤ f) (hN : LieModel N .PSU 4 p f)
    (G : Subgroup (MulAut N)) (hInn : (MulAut.conj : N →* MulAut N).range ≤ G) (α : G)
    (J : Subgroup G) (hα : orderOf α = 2)
    (hJN : J ≤ (MulAut.conj : N →* MulAut N).range.subgroupOf G)
    (hJc : J ≤ centralizer ({α} : Set G))
    (hJ : IsComponent (J.subgroupOf (centralizer ({α} : Set G))))
    (hstd : IsStandardSubgroup J) (hodd : Odd (Nat.card (center J)))
    (hsmall : Nonempty (J ⧸ center J ≃* alternatingGroup (Fin 7)) ∨
      ∃ s t : ℕ, s.Prime ∧ s ≠ 2 ∧ 1 ≤ t ∧ 5 ≤ s ^ t ∧
        LieModel (J ⧸ center J) .PSL 2 s t) :
    LieModel (J ⧸ center J) .PSL 2 p (2 * f) := by
  classical
  have hM := statedClassicalModel_of_lieModel hN (by simp [chevalleyExceptionalTags])
    (by simp [reeTitsTags]) (by decide)
  have : IsSimpleGroup N := (ClassicalGroups.Unitary.fam_PSU_simplicity N 4 p f hM).2
  have hL : CFSG.Assembly.IsComponentOf J (centralizer ({α} : Set G)) :=
    (isComponentOf_iff_isComponent_subgroupOf hJc).2 hJ
  have hZ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative (nonabelian_of_inn_component hJN hL)
  obtain ⟨-, hWnab⟩ := innIn_simple_nonabelian G hZ hInn
  have hCW := centralizer_innIn G hZ hInn
  obtain ⟨-, K, _, _, hK, ⟨φ⟩⟩ := id hM
  have hud : UnitaryFieldData p f K := ⟨hp, hf, by rw [hK, ← pow_mul, mul_comm]⟩
  let θ : innIn G ≃* StatedProj (StatedSU 4 (p ^ f) K) := (innInEquiv G hZ hInn).trans φ
  have : IsSimpleGroup (StatedProj (StatedSU 4 (p ^ f) K)) := φ.symm.isSimpleGroup
  have hnabP : ∃ x y : StatedProj (StatedSU 4 (p ^ f) K), x * y ≠ y * x := by
    obtain ⟨x, y, hxy⟩ := hWnab
    refine ⟨θ x, θ y, fun h => hxy (θ.injective ?_)⟩
    rw [map_mul, map_mul, h]
  have hZP := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnabP
  have hLCW := Assembly.IsComponentOf.of_le_of_le hL (le_inf hJN hL.1) inf_le_right
  obtain ⟨ρ, X, hinj, hinn, hX, hLX, ⟨eLX⟩⟩ := fixed_component_of_socle hCW θ hZP hLCW
  have hW := noTightWitness_of_isStandardSubgroup hinj hinn (conj_injective_of_center_bot hZP)
    hstd hLX
  have hsX := smallSource_of_mulEquiv eLX (smallSource_of_small hodd hsmall)
  have hα' : ∀ y, ρ α (ρ α y) = y := by
    intro y
    have hαα : α * α = 1 := by rw [← pow_two, ← hα, pow_orderOf_eq_one]
    rw [← MulAut.mul_apply, ← map_mul, hαα, map_one, MulAut.one_apply]
  have hα1 : ρ α ≠ 1 := by
    intro h
    have h1 : orderOf (ρ α) = orderOf α := orderOf_injective ρ hinj α
    rw [h, orderOf_one, hα] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨A, ψ, hAu, hψ, hcase⟩ := Catalog7U4.exists_lift hud hp2 (ρ α) hα'
  let eJ : ↥J ⧸ center ↥J ≃* ↥X ⧸ center ↥X :=
    QuotientGroup.congr _ _ eLX (Subgroup.map_center_eq eLX)
  have h4 : 4 ≤ p ^ (2 * f) := by
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    calc 4 ≤ 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right hp.pos (by omega)
  have : Finite K := hud.finite
  rcases hcase with ⟨hψA, c₀, hAA⟩ | ⟨hψA, z, hAA⟩
  · obtain ⟨⟨eP⟩, -⟩ := psu4_inner_case hud hp2 hα1 hX hsX hAu hψ hψA hAA
    exact lieModel_psl2_of_card hp h4 hud.card (eJ.trans eP)
  · obtain ⟨E', _, _, hE', ⟨eP⟩⟩ :=
      CF23I.u4_anti_type hud hp2 hX hsX hW hAu hψ hψA hAA
    exact lieModel_psl2_of_card hp h4
      (by rw [hE', hud.card_fixedField, ← pow_mul, mul_comm]) (eJ.trans eP)

end CFSG.ComponentClassification.GSThmB.Cov
