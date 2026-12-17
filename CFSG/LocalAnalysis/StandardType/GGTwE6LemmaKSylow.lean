module

public import CFSG.LocalAnalysis.StandardType.GGTwE6LemmaKData
public import CFSG.HardMathSupport.Timmesfeld.Tables.T1b.E6WeylFix
import CFSG.Mathlib.Data.Nat.Factorization.Defs

public noncomputable section

namespace CFSG.StandardType.TwE6LemmaK

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.AGLEmbedding.R3
  CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open scoped Matrix

@[expose] def lemKP : Subgroup (WeylGroup Tag.E6) where
  carrier := {w | e6WeylMat w ∈ e6SylMats}
  mul_mem' {a b} ha hb := by
    have ha' : e6WeylMat a ∈ e6SylMats := ha
    have hb' : e6WeylMat b ∈ e6SylMats := hb
    have h := CFSG.HardMathSupport.Timmesfeld.Tables.T1b.mul_mem_e6SylMats ha' hb'
    rw [← map_mul] at h
    exact h
  one_mem' := by
    have h := one_mem_e6SylMats
    rw [← map_one e6WeylMat] at h
    exact h
  inv_mem' {w} hw := by
    have hw' : e6WeylMat w ∈ e6SylMats := hw
    have hpos := orderOf_pos w
    have h : w⁻¹ = w ^ (orderOf w - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    have h2 := CFSG.HardMathSupport.Timmesfeld.Tables.T1b.pow_mem_e6SylMats hw' (orderOf w - 1)
    rw [← map_pow, ← h] at h2
    exact h2

theorem mem_lemKP {w : WeylGroup Tag.E6} : w ∈ lemKP ↔ e6WeylMat w ∈ e6SylMats := Iff.rfl

section Sylow


theorem card_lemKP : Nat.card lemKP = 81 := by
  rw [← HardMathSupport.Timmesfeld.Tables.T1b.card_e6SylMats, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun w => ⟨e6WeylMat w, mem_lemKP.1 w.2⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (e6WeylMat_injective (congrArg Subtype.val h))
  · rintro ⟨M, hM⟩
    obtain ⟨A, hA, rfl⟩ := mem_e6SylMats.1 hM
    obtain ⟨w, hw⟩ := mem_mrange_of_mem_e6SylL hA
    exact ⟨⟨w, mem_lemKP.2 (hw ▸ hM)⟩, Subtype.ext hw⟩

theorem exists_conj_le_lemKP {H : Subgroup (WeylGroup Tag.E6)} (hH : IsPGroup 3 H) :
    ∃ g : WeylGroup Tag.E6, ∀ x ∈ H, g⁻¹ * x * g ∈ lemKP := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card lemKP = 3 ^ (Nat.card (WeylGroup Tag.E6)).factorization 3 := by
    rw [card_lemKP, HardMathSupport.Timmesfeld.Tables.T1b.card_weylGroup_E6, factorization_51840]
    norm_num
  let Q : Sylow 3 (WeylGroup Tag.E6) := Sylow.ofCard lemKP hcard
  have hQ : (Q : Subgroup (WeylGroup Tag.E6)) = lemKP := Sylow.coe_ofCard lemKP hcard
  obtain ⟨P, hHP⟩ := hH.exists_le_sylow
  obtain ⟨g, hg⟩ :=
    MulAction.IsPretransitive.exists_smul_eq (M := WeylGroup Tag.E6)
      (P : Sylow 3 (WeylGroup Tag.E6)) Q
  refine ⟨g⁻¹, fun x hx => ?_⟩
  have hxP : x ∈ P := hHP hx
  have hmem : g * x * g⁻¹ ∈ (g • P : Sylow 3 (WeylGroup Tag.E6)) := by
    change g * x * g⁻¹ ∈ ((g • P : Sylow 3 (WeylGroup Tag.E6)) :
      Subgroup (WeylGroup Tag.E6))
    rw [Sylow.coe_subgroup_smul, ← MulAut.conj_apply g x]
    exact Subgroup.smul_mem_pointwise_smul_iff.2 hxP
  rw [hg] at hmem
  change g * x * g⁻¹ ∈ (Q : Subgroup (WeylGroup Tag.E6)) at hmem
  rw [hQ] at hmem
  simpa [inv_inv] using hmem

end Sylow

end CFSG.StandardType.TwE6LemmaK
