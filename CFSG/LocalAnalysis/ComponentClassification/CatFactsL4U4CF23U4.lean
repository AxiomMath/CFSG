module

public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Split
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23Wit
public import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog7U4Lift
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Anti
public import CFSG.LocalAnalysis.ComponentClassification.FooteLitCF23Base
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Split
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public noncomputable section

namespace CFSG.ComponentClassification.GSThmB.CF23I

open CFSG Subgroup Module Matrix CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.ComponentClassification.CatalogueBUnitaryB CFSG.LinearGroups
open CFSG.ComponentClassification.RestrictedStd
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.GSThmB.Catalog7L4EU
open CFSG.ComponentClassification.OddClassSelector
open CFSG.ComponentClassification.CatFactsL4U4.UnitaryOut (uStar)

theorem lieModel_of_psl2_equiv {Y : Type} [Group Y] {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) {F : Type} [Field F] [Finite F] (hF : Nat.card F = p ^ (2 * f))
    (e : Y ≃* GorensteinWalter.PSL2 F) : LieModel Y .PSL 2 p (2 * f) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h9 : 9 ≤ p ^ (2 * f) :=
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right hp.pos (by omega)
  have hodd : Odd (p ^ (2 * f)) := (hp.odd_of_ne_two hp2).pow
  have hm := OddSelector.statedClassicalModel_psl_two hp (by omega) hF
    (fun h2 => by rw [h2] at hodd; exact (Nat.not_odd_iff_even.mpr even_two) hodd) (by omega)
  exact LieModel.of_mulEquiv
    (e.trans (projectiveSpecialLinearGroupEquivStatedProj 2 F)).symm (Or.inl ⟨by decide, hm⟩)

section Anti

variable {p f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

end Anti

theorem u4_socle_false {H : Type} [Group H] {W : Subgroup H} [W.Normal]
    (hCW : centralizer (W : Set H) = ⊥) {a : H} (ha : orderOf a = 2) {L : Subgroup H}
    (hLCW : CFSG.Assembly.IsComponentOf L (W ⊓ centralizer {a}))
    (hstd : CFSG.IsStandardSubgroup L)
    (hsm : (∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ f ∧ 5 ≤ p ^ f ∧
        LieModel (↥L ⧸ center ↥L) .PSL 2 p f) ∨
      Nonempty (↥L ⧸ center ↥L ≃* alternatingGroup (Fin 7)))
    (hZL : Odd (Nat.card (center ↥L))) {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (hexc : ¬ LieModel (↥L ⧸ center ↥L) .PSL 2 p (2 * f))
    (hM : LieModel W .PSU 4 p f) : False := by
  classical
  obtain ⟨-, K, _, _, hK, ⟨φ⟩⟩ :=
    HarrisLit.T1.F3FG.lieModel_classical (by decide) hM
  have hud : UnitaryFieldData p f K := ⟨hp, hf, by rw [hK, ← pow_mul, mul_comm]⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite K := hud.finite
  have : IsSimpleGroup (StatedProj (StatedSU 4 (p ^ f) K)) :=
    CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU K p f hK 4 (by norm_num)
      (by simp)
  have hnab : ∃ x y : StatedProj (StatedSU 4 (p ^ f) K), x * y ≠ y * x := by
    by_contra hc
    push Not at hc
    have hWle : W ≤ centralizer (W : Set H) := by
      intro w hw
      rw [mem_centralizer_iff]
      intro v hv
      have h1 := hc (φ ⟨v, hv⟩) (φ ⟨w, hw⟩)
      rw [← map_mul, ← map_mul] at h1
      exact congrArg Subtype.val (φ.injective h1)
    rw [hCW] at hWle
    obtain ⟨x, hx⟩ := exists_ne (1 : StatedProj (StatedSU 4 (p ^ f) K))
    apply hx
    have hw := hWle (φ.symm x).2
    rw [mem_bot] at hw
    have h1 : φ.symm x = 1 := Subtype.ext hw
    rw [← φ.apply_symm_apply x, h1, map_one]
  have hZ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnab
  obtain ⟨ρ, X, hinj, hinn, hX, hLX, ⟨eLX⟩⟩ := fixed_component_of_socle hCW φ hZ hLCW
  have hW := noTightWitness_of_isStandardSubgroup hinj hinn (conj_injective_of_center_bot hZ) hstd hLX
  have hsX : SmallSource X := smallSource_of_mulEquiv eLX (smallSource_of_cf23 hsm hZL)
  have ha2 : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
  have hα : ∀ y, ρ a (ρ a y) = y := by
    intro y
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, ha2, map_one, MulAut.one_apply]
  have hα1 : ρ a ≠ 1 := by
    intro h1
    have h2 : orderOf (ρ a) = orderOf a := orderOf_injective ρ hinj a
    rw [h1, orderOf_one, ha] at h2
    exact absurd h2 (by norm_num)
  have hexcX : ∀ (F : Type) [Field F] [Finite F], Nat.card F = p ^ (2 * f) →
      Nonempty (↥X ⧸ center ↥X ≃* GorensteinWalter.PSL2 F) → False := by
    intro F _ _ hF ⟨eP⟩
    exact hexc (lieModel_of_psl2_equiv hp hp2 hf hF ((centerQuotientCongr eLX).trans eP))
  obtain ⟨B, ψ, hBu, hψ, hcase⟩ := Catalog7U4.exists_lift hud hp2 (ρ a) hα
  rcases hcase with ⟨hψB, c₀, hBB⟩ | ⟨hψB, z, hBB⟩
  · obtain ⟨⟨eP⟩, -⟩ := psu4_inner_case hud hp2 hα1 hX hsX hBu hψ hψB hBB
    exact hexcX K (by rw [hK, ← pow_mul, mul_comm f 2]) ⟨eP⟩
  · obtain ⟨E', _, _, hE', heP⟩ := u4_anti_type hud hp2 hX hsX hW hBu hψ hψB hBB
    exact hexcX E' (by rw [hE', hud.card_fixedField, ← pow_mul, mul_comm f 2]) heP

theorem cf23InnerFusionFor_PSU4 :
    CF23InnerFusionFor fun Y _ => ∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ f ∧
      LieModel Y .PSU 4 p f := by
  intro G _ _ N hN hC hτ α J hα hJN hJα hJ hstd hsm hZ hexc
  exfalso
  obtain ⟨p, f, hp, hp2, hf, hM⟩ := hτ
  have := hN
  exact u4_socle_false hC hα (isComponentOf_of_cf23 hJN hJα hJ) hstd hsm hZ hp hp2 hf
    (fun h => hexc (Or.inr (Or.inl ⟨p, f, hp, hp2, hf, h, Or.inr (Or.inl hM)⟩))) hM

end CFSG.ComponentClassification.GSThmB.CF23I
