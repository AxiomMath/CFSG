module

public import CFSG.GH74.L5U5.IdentChain
public import CFSG.ClassicalInvolution.WeakCT.Standard
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.ClassicalInvolution.WeakCT.Standard

public section

namespace CFSG.GH74.L5U5

open CFSG.ClassicalInvolution.WeakCT CFSG.Blueprint CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

section StandardPair

variable {K : Type} [Field K] {G : Type} [Group G]

end StandardPair

section Identification

variable {K : Type} [Field K] [Finite K]

theorem exists_surjection_iSup (p f : ℕ) (hp : p.Prime) (hK : Nat.card K = p ^ f)
    (hq : 3 ≤ p ^ f) {n : ℕ} (hn : 3 ≤ n) {G : Type} [Group G] (J : Fin n → Subgroup G)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ x ∈ J i, ∀ y ∈ J j, x * y = y * x)
    (hpair : ∀ i j : Fin n, (j : ℕ) = i + 1 → ∃ W, LinearBlockStandardPair K W (J i) (J j)) :
    ∃ ψ : SL(n + 1, K) →* G, ψ.range = ⨆ i, J i ∧
      ψ.ker ≤ Subgroup.center SL(n + 1, K) ∧ CFSG.IsQuasisimple ↥(⨆ i, J i) ∧
      LieModel (↥(⨆ i, J i) ⧸ Subgroup.center ↥(⨆ i, J i)) StatedLieTag.PSL (n + 1) p f := by
  set N : Subgroup G := ⨆ i, J i with hN
  have hJN : ∀ i, J i ≤ N := fun i => le_iSup J i
  have hgen : ⨆ i, (J i).subgroupOf N = ⊤ := by
    apply Subgroup.map_injective N.subtype_injective
    rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
    simp only [Subgroup.subgroupOf_map_subtype, inf_of_le_left (hJN _)]
    exact hN.symm
  obtain ⟨ψ', hsurj, hker, hqs, hmodel⟩ := weakCT_recognition_of_pairs_ge_three K p f hp hK hq hn
    (X := ↥N) (U := fun i => (J i).subgroupOf N)
    (fun i j hij x hx y hy => Subtype.ext (hcomm i j hij x hx y hy))
    (fun i j hj => by
      obtain ⟨W, hW⟩ := hpair i j hj
      exact ⟨W.subgroupOf N, linearBlockStandardPair_subgroupOf hW N (hJN i) (hJN j)⟩)
    hgen
  refine ⟨N.subtype.comp ψ', ?_, ?_, hqs, hmodel⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hsurj, Subgroup.map_top,
      Subgroup.range_subtype]
  · rw [MonoidHom.ker_comp_of_injective ψ' N.subtype N.subtype_injective]
    exact hker

theorem exists_surjection_A4 (p f : ℕ) (hp : p.Prime) (hK : Nat.card K = p ^ f)
    (hq : 3 ≤ p ^ f) {G : Type} [Group G] (J : Fin 4 → Subgroup G)
    (hcomm : ∀ i j : Fin 4, (i : ℕ) + 1 < j → ∀ x ∈ J i, ∀ y ∈ J j, x * y = y * x)
    (hpair : ∀ i j : Fin 4, (j : ℕ) = i + 1 → ∃ W, LinearBlockStandardPair K W (J i) (J j)) :
    ∃ ψ : SL(5, K) →* G, ψ.range = ⨆ i, J i ∧
      ψ.ker ≤ Subgroup.center SL(5, K) ∧ CFSG.IsQuasisimple ↥(⨆ i, J i) ∧
      LieModel (↥(⨆ i, J i) ⧸ Subgroup.center ↥(⨆ i, J i)) StatedLieTag.PSL 5 p f :=
  exists_surjection_iSup p f hp hK hq (n := 4) (by norm_num) J hcomm hpair

theorem lieModel_iSup_of_isSimpleGroup (p f : ℕ) (hp : p.Prime) (hK : Nat.card K = p ^ f)
    (hq : 3 ≤ p ^ f) {n : ℕ} (hn : 3 ≤ n) {G : Type} [Group G] (J : Fin n → Subgroup G)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ x ∈ J i, ∀ y ∈ J j, x * y = y * x)
    (hpair : ∀ i j : Fin n, (j : ℕ) = i + 1 → ∃ W, LinearBlockStandardPair K W (J i) (J j))
    (hs : IsSimpleGroup ↥(⨆ i, J i)) :
    LieModel ↥(⨆ i, J i) StatedLieTag.PSL (n + 1) p f := by
  obtain ⟨-, -, -, hqs, hmodel⟩ := exists_surjection_iSup p f hp hK hq hn J hcomm hpair
  have hZ := center_eq_bot_of_isQuasisimple_of_isSimpleGroup hqs hs
  exact LieModel.of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot) hmodel

theorem lieModel_A4_of_isSimpleGroup (p f : ℕ) (hp : p.Prime) (hK : Nat.card K = p ^ f)
    (hq : 3 ≤ p ^ f) {G : Type} [Group G] (J : Fin 4 → Subgroup G)
    (hcomm : ∀ i j : Fin 4, (i : ℕ) + 1 < j → ∀ x ∈ J i, ∀ y ∈ J j, x * y = y * x)
    (hpair : ∀ i j : Fin 4, (j : ℕ) = i + 1 → ∃ W, LinearBlockStandardPair K W (J i) (J j))
    (hs : IsSimpleGroup ↥(⨆ i, J i)) :
    LieModel ↥(⨆ i, J i) StatedLieTag.PSL 5 p f :=
  lieModel_iSup_of_isSimpleGroup p f hp hK hq (n := 4) (by norm_num) J hcomm hpair hs

theorem lieModel_of_iSup_eq_top (p f : ℕ) (hp : p.Prime) (hK : Nat.card K = p ^ f)
    (hq : 3 ≤ p ^ f) {n : ℕ} (hn : 3 ≤ n) {G : Type} [Group G] (J : Fin n → Subgroup G)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ x ∈ J i, ∀ y ∈ J j, x * y = y * x)
    (hpair : ∀ i j : Fin n, (j : ℕ) = i + 1 → ∃ W, LinearBlockStandardPair K W (J i) (J j))
    (hgen : ⨆ i, J i = ⊤) (hs : IsSimpleGroup G) : LieModel G StatedLieTag.PSL (n + 1) p f := by
  let e : ↥(⨆ i, J i) ≃* G := (MulEquiv.subgroupCongr hgen).trans Subgroup.topEquiv
  exact LieModel.of_mulEquiv e
    (lieModel_iSup_of_isSimpleGroup p f hp hK hq hn J hcomm hpair
      ((MulEquiv.isSimpleGroup_congr e).mpr hs))

theorem lieModel_A4_of_iSup_eq_top (p f : ℕ) (hp : p.Prime) (hK : Nat.card K = p ^ f)
    (hq : 3 ≤ p ^ f) {G : Type} [Group G] (J : Fin 4 → Subgroup G)
    (hcomm : ∀ i j : Fin 4, (i : ℕ) + 1 < j → ∀ x ∈ J i, ∀ y ∈ J j, x * y = y * x)
    (hpair : ∀ i j : Fin 4, (j : ℕ) = i + 1 → ∃ W, LinearBlockStandardPair K W (J i) (J j))
    (hgen : ⨆ i, J i = ⊤) (hs : IsSimpleGroup G) : LieModel G StatedLieTag.PSL 5 p f :=
  lieModel_of_iSup_eq_top p f hp hK hq (n := 4) (by norm_num) J hcomm hpair hgen hs

end Identification

end CFSG.GH74.L5U5
