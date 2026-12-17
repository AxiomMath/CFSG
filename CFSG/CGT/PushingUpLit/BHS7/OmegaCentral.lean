module

public import CFSG.CGT.PushingUpLit.BHS7.OmegaBasic

public section

namespace CFSG.CGT.PushingUpLit.BHS7

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.A1b CFSG.QuasithinUnique CFSG.RankThree.PartOne
  CFSG.CGT.PushingUpLit CFSG.CGT.PushingUpLit.BHS CFSG.CGT.PushingUpLit.BHS6
open scoped commutatorElement

variable {Γ : Type} [Group Γ]

@[expose] def omegaJoin (G T : Subgroup Γ) : Subgroup Γ := ⨆ E ∈ omegaSet G T, E

@[expose] def omegaW (G T : Subgroup Γ) : Subgroup Γ := ⨆ E ∈ omegaSet G T, blockW E

@[expose] def omegaR (G T : Subgroup Γ) : Subgroup Γ :=
  G ⊓ Subgroup.centralizer (omegaW G T : Set Γ)

theorem blockW_conjSub (g : Γ) (E : Subgroup Γ) :
    blockW (A1b.conjSub g E) = A1b.conjSub g (blockW E) := by
  unfold blockW
  rw [pCoreOf_conjSub, omegaOneCenterOf_conjSub, commutator_conjSub]

theorem mem_normalizer_biSup {𝒮 : Set (Subgroup Γ)} (f : Subgroup Γ → Subgroup Γ) {g : Γ}
    (hf : ∀ K, A1b.conjSub g (f K) = f (A1b.conjSub g K))
    (hf' : ∀ K, A1b.conjSub g⁻¹ (f K) = f (A1b.conjSub g⁻¹ K))
    (h : ∀ K ∈ 𝒮, A1b.conjSub g K ∈ 𝒮) (h' : ∀ K ∈ 𝒮, A1b.conjSub g⁻¹ K ∈ 𝒮) :
    g ∈ Subgroup.normalizer ((⨆ K ∈ 𝒮, f K : Subgroup Γ) : Set Γ) := by
  have key : ∀ z : Γ, (∀ K, A1b.conjSub z (f K) = f (A1b.conjSub z K)) →
      (∀ K ∈ 𝒮, A1b.conjSub z K ∈ 𝒮) →
      A1b.conjSub z (⨆ K ∈ 𝒮, f K : Subgroup Γ) ≤ ⨆ K ∈ 𝒮, f K := by
    intro z hz hz'
    rw [conjSub_iSup]
    refine iSup_le fun K => ?_
    rw [conjSub_iSup]
    refine iSup_le fun hK => ?_
    rw [hz K]
    exact le_iSup₂_of_le (f := fun (K' : Subgroup Γ) (_ : K' ∈ 𝒮) => f K')
      (A1b.conjSub z K) (hz' K hK) le_rfl
  exact FourTwoTools.mem_normalizer_of_conjSub_le (key g hf h) (key g⁻¹ hf' h')

variable {G T : Subgroup Γ}

theorem omegaJoin_le : omegaJoin G T ≤ G := by
  refine iSup₂_le fun E hE => ?_
  obtain ⟨g, -, hb⟩ := (mem_btBlocksMax_of_mem_bStarG hE.1).1
  exact hb.le

theorem le_normalizer_omegaW : G ≤ Subgroup.normalizer ((omegaW G T : Subgroup Γ) : Set Γ) :=
  fun g hg =>
    mem_normalizer_biSup blockW (fun K => (blockW_conjSub g K).symm)
      (fun K => (blockW_conjSub g⁻¹ K).symm) (fun _ hK => conjSub_mem_omegaSet hK hg)
      (fun _ hK => conjSub_mem_omegaSet hK (G.inv_mem hg))

theorem le_normalizer_omegaR : G ≤ Subgroup.normalizer ((omegaR G T : Subgroup Γ) : Set Γ) :=
  fun _ hg => Subgroup.inf_normalizer_le_normalizer_inf
    ⟨Subgroup.le_normalizer hg, B6.le_normalizer_centralizer le_normalizer_omegaW hg⟩

theorem omegaR_le : omegaR G T ≤ G := inf_le_left

theorem blockW_le_omegaW {E : Subgroup Γ} (hE : E ∈ omegaSet G T) : blockW E ≤ omegaW G T :=
  le_iSup₂_of_le (f := fun (E' : Subgroup Γ) (_ : E' ∈ omegaSet G T) => blockW E') E hE le_rfl

theorem le_omegaJoin {E : Subgroup Γ} (hE : E ∈ omegaSet G T) : E ≤ omegaJoin G T :=
  le_iSup₂_of_le (f := fun (E' : Subgroup Γ) (_ : E' ∈ omegaSet G T) => E') E hE le_rfl

variable [Finite Γ]

theorem omega_not_le_omegaR (h : MinCex G T) {E : Subgroup Γ}
    (hE : E ∈ omegaSet G T) : ¬ E ≤ omegaR G T := by
  intro hER
  have hEb : IsBTBlock G T E := omega_isBTBlock h hE
  have hWne : blockW E ≠ ⊥ := by
    rw [blockW_eq_pCoreOf hEb]
    exact pCoreOf_ne_bot hEb (charTwo_of_isBTBlock h.charTwo h.sylow hEb)
  have hperf : ⁅blockW E, E⁆ = blockW E := by
    rw [blockW_eq_pCoreOf hEb]
    exact hEb.perfect
  apply hWne
  rw [← hperf, eq_bot_iff, Subgroup.commutator_le]
  intro w hw e he
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact Subgroup.mem_centralizer_iff.mp (hER he).2 w (blockW_le_omegaW hE hw)

end CFSG.CGT.PushingUpLit.BHS7
