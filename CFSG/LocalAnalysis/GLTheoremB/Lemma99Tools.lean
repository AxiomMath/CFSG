module

public import CFSG.LocalAnalysis.GLTheoremB.Lemma911Tools
public import CFSG.LocalAnalysis.GLTheoremB.Prop98Proof
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremB

open CFSG.Open

section Generic

variable {Q : Type*} [Group Q]

theorem commutator_le_iSup_conj (S Y : Subgroup Q) : ⁅S, Y⁆ ≤ ⨆ y ∈ Y, GLBConj y S := by
  have hconj : ∀ y ∈ Y, GLBConj y S ≤ ⨆ y ∈ Y, GLBConj y S := fun y hy =>
    le_iSup₂_of_le y hy le_rfl
  refine Subgroup.commutator_le.2 fun s hs y hy => ?_
  have h1 : s ∈ ⨆ y ∈ Y, GLBConj y S := hconj 1 Y.one_mem (by rw [gLBConj_one]; exact hs)
  have h2 : y * s⁻¹ * y⁻¹ ∈ ⨆ y ∈ Y, GLBConj y S := by
    refine hconj y⁻¹ (Y.inv_mem hy) ?_
    rw [mem_gLBConj]
    simpa [mul_assoc] using S.inv_mem hs
  rw [commutatorElement_def]
  have : s * y * s⁻¹ * y⁻¹ = s * (y * s⁻¹ * y⁻¹) := by group
  rw [this]
  exact Subgroup.mul_mem _ h1 h2

theorem mem_normalizer_biSup {ι : Type*} {s : Set ι} {F : ι → Subgroup Q} {g : Q}
    (h : ∀ i ∈ s, g ∈ Subgroup.normalizer (F i : Set Q)) :
    g ∈ Subgroup.normalizer ((⨆ i ∈ s, F i : Subgroup Q) : Set Q) := by
  rw [mem_normalizer_iff_gLBConj_eq]
  simp only [GLBConj, Subgroup.map_iSup]
  refine iSup_congr fun i => iSup_congr fun hi => ?_
  exact mem_normalizer_iff_gLBConj_eq.1 (h i hi)

theorem commutator_le_of_le_sup_centralizes {X A B' Y : Subgroup Q}
    (hXA : X ≤ Subgroup.normalizer (A : Set Q)) (hAB : A ≤ Subgroup.centralizer (B' : Set Q))
    (hXB : X ≤ Subgroup.centralizer (B' : Set Q)) (hY : Y ≤ A ⊔ B') : ⁅X, Y⁆ ≤ A := by
  refine Subgroup.commutator_le.2 fun x hx y hy => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_le_centralizer' hAB (hY hy)
  have hxb : x * b * x⁻¹ = b := by
    have := (Subgroup.mem_centralizer_iff.1 (hXB hx)) b hb
    calc x * b * x⁻¹ = b * x * x⁻¹ := by rw [this]
      _ = b := by group
  have hxa : x * a * x⁻¹ ∈ A := (Subgroup.mem_normalizer_iff.1 (hXA hx) a).1 ha
  rw [commutatorElement_def]
  have e : x * (a * b) * x⁻¹ * (a * b)⁻¹ = (x * a * x⁻¹) * a⁻¹ := by
    calc x * (a * b) * x⁻¹ * (a * b)⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) * b⁻¹ * a⁻¹ := by group
      _ = (x * a * x⁻¹) * a⁻¹ := by rw [hxb]; group
  rw [e]
  exact A.mul_mem hxa (A.inv_mem ha)

end Generic

section Balanced

variable {G : Type} [Group G] [Finite G] {m p : ℕ}

theorem barX_le_centralizer_of_balanced (i11 : Input11_6) (l23 : Lemma23)
    (hSt : GLStanding G m p) {B : Subgroup G} (hB : IsBOneMax p B) {b : G} (hb : b ∈ B)
    (hb1 : b ≠ 1) {S L : Subgroup G} (hSC : S ≤ Subgroup.centralizer ({b} : Set G))
    (hS2 : IsPGroup 2 S) (hBS : B ≤ Subgroup.normalizer (S : Set G))
    (hL : GLAPComponent p (Subgroup.centralizer ({b} : Set G)) L)
    (hbal : IsStronglyLocallyOneBalanced p B b L) :
    barX p (Subgroup.centralizer ({b} : Set G)) S ≤
      Subgroup.centralizer ((barX p (Subgroup.centralizer ({b} : Set G)) L :
        Subgroup (↥(Subgroup.centralizer ({b} : Set G)) ⧸
          GLAPPrimeCore p ↥(Subgroup.centralizer ({b} : Set G)))) : Set _) := by
  have hp := hSt.prime
  have hp2 := hSt.ne_two
  have : Fact p.Prime := ⟨hp⟩
  set C := Subgroup.centralizer ({b} : Set G) with hC
  have hBC : B ≤ C := GLTheoremA.isElemAbelian_le_centralizer hB.1.1 hb
  have hCtop : C ≠ ⊤ := centralizer_singleton_ne_top hSt hb1
  have hB' : IsSCp p ⊤ (B.subgroupOf C) := isSCp_subgroupOf (l23 G m p hSt B hB) hBC
  have hrank : GLATwoLocalRank p ↥C ≤ CFSG.Open.pRank p (B.subgroupOf C) := by
    refine (glaTwoLocalRank_subgroup_le hp.one_lt C).trans ?_
    rw [hSt.rank_eq]
    refine CFSG.SectionRank.le_pRank hp.one_lt le_rfl hB'.2.1 ?_
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBC).toEquiv, hSt.card_eq hB]
  have hSL : S ≤ Subgroup.normalizer (L : Set G) :=
    le_normalizer_of_input11_6 i11 hSt.kProper hp hp2 hCtop hBC hSC (l23 G m p hSt B hB)
      hrank hS2 hBS hL
  have hcomm : ⁅L, S⁆ ≤ GLAPPrimeCoreOf p L :=
    hbal S (le_inf hSL hSC) (coprime_card_of_isPGroup_two hp hp2 hS2) (fun g hg => hBS hg.1)
  refine barX_le_centralizer fun s hs t ht _ _ => ?_
  have h3 : s * t * s⁻¹ * t⁻¹ ∈ ⁅S, L⁆ := Subgroup.commutator_mem_commutator hs ht
  rw [Subgroup.commutator_comm] at h3
  exact glaPPrimeCoreOf_le_of_isSubnormal hp hL.2.1 (hcomm h3)

end Balanced

section Quasisimple

open scoped commutatorElement

variable {Q : Type*} [Group Q]

end Quasisimple

end CFSG.LocalAnalysis.GLTheoremB
