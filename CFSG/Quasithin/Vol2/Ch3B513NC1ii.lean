module

public import CFSG.Quasithin.Vol2.Ch3B513NC1
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.GroupTheory.Index_4

public section

namespace CFSG.Quasithin.B513N

open CFSG.Open CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank

variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem card_fixV_inf_le_of_nat {L D : Subgroup (MulAut W)} {d : ℕ} {K : Type} [Field K]
    [Finite K] {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) K)} {I : Subgroup W}
    {π : (FFModel.nat Γ).Gam →* ↥L} (hr : (FFModel.nat Γ).RealizesVia L I ⊥ π) {γ : ↥Γ}
    (hγ : γ ≠ 1) (hγD : ((π γ : ↥L) : MulAut W) ∈ D) :
    Nat.card ↥(fixV D ⊓ I) ≤ Nat.card K ^ (d - 1) := by
  obtain ⟨β, hβs, hβk, hβe⟩ := FFModel.RealizesVia.coord rfl rfl hr
  have hFI : fixV D ⊓ I ≤ I := inf_le_right
  let g : ↥(fixV D ⊓ I) →* Multiplicative (Fin d → K) := β.comp (Subgroup.inclusion hFI)
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have := (hβk _).1 hx
    rw [Subgroup.mem_bot] at this
    exact Subtype.ext this
  refine le_trans (Nat.card_le_card_of_injective
    (fun x => (⟨g x, ?_⟩ : {y : Multiplicative (Fin d → K) // natAct Γ γ y = y})) ?_)
    (card_fix_natAct_le Γ hγ)
  · have hfix : ((π γ : ↥L) : MulAut W) (x : W) = x := x.2.1 _ hγD
    have hu : ((π γ : ↥L) : MulAut W) ((x : W)) ∈ I := by rw [hfix]; exact hFI x.2
    have h1 := hβe γ ⟨x, hFI x.2⟩ hu
    have h2 : (⟨((π γ : ↥L) : MulAut W) (x : W), hu⟩ : ↥I) = ⟨x, hFI x.2⟩ :=
      Subtype.ext hfix
    rw [h2] at h1
    exact h1.symm
  · intro x y hxy
    have h1 : g x = g y :=
      congrArg (fun t : {y : Multiplicative (Fin d → K) // natAct Γ γ y = y} => t.1) hxy
    exact hinj h1

theorem c1ii_holds : C1ii := by
  intro W _ _ hW G hne hB53 h1 hii
  generalize quasithinGenFitting G = L at hii
  obtain ⟨hGL, n, K, _, _, hK, I, π, hind, hsup, hreal, -, -⟩ := hii
  have hJ : G = ffJ G := hB53.2.1
  obtain ⟨D, hD⟩ := B56.exists_isFFStarMin hne hJ
  have hDL : D ≤ L := hD.1.1.trans hGL.le
  obtain ⟨d₀, hd₀, hd₀1⟩ : ∃ x ∈ D, x ≠ 1 := by
    by_contra h
    push Not at h
    exact hD.1.2.1 (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (h x hx))
  obtain ⟨γ, hγ⟩ : ∃ γ : ↥(CFSG.Assembly.LowTwoRank.StatedSL 3 K), π γ = ⟨d₀, hDL hd₀⟩ :=
    (hreal 0).1 _
  have hγ1 : γ ≠ 1 := by
    rintro rfl
    apply hd₀1
    have := congrArg Subtype.val hγ
    rw [map_one] at this
    exact this.symm
  have hγD : ((π γ : ↥L) : MulAut W) ∈ D := by rw [hγ]; exact hd₀
  have hU2 : I 0 ⊔ I 1 = commV L := by
    rw [← hsup]
    apply le_antisymm (sup_le (le_iSup I 0) (le_iSup I 1))
    refine iSup_le fun i => ?_
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have hdisj : I 0 ⊓ I 1 = ⊥ := by
    have := hind.disjoint_biSup (x := 0) (y := {1}) (by simp)
    rw [iSup_singleton] at this
    exact disjoint_iff.1 this
  have hinv : ∀ i, ∀ x ∈ D, ∀ u ∈ I i, x u ∈ I i := fun i x hx u hu =>
    (hreal i).2.2.2.1 ⟨x, hDL hx⟩ u hu
  have hF : Nat.card ↥(fixV D ⊓ commV L) ≤ Nat.card K ^ 2 * Nat.card K ^ 2 := by
    rw [← hU2]
    calc Nat.card ↥(fixV D ⊓ (I 0 ⊔ I 1))
        ≤ Nat.card ↥((fixV D ⊓ I 0) ⊔ (fixV D ⊓ I 1)) :=
          Subgroup.card_le_of_le (B51Sum.fixV_inf_sup_le hdisj (hinv 0) (hinv 1))
      _ ≤ Nat.card ↥(fixV D ⊓ I 0) * Nat.card ↥(fixV D ⊓ I 1) := card_sup_le _ _
      _ ≤ Nat.card K ^ 2 * Nat.card K ^ 2 := by
          refine Nat.mul_le_mul ?_ ?_
          · exact card_fixV_inf_le_of_nat (hreal 0) hγ1 hγD
          · exact card_fixV_inf_le_of_nat (hreal 1) hγ1 hγD
  have hIcard : ∀ i, Nat.card (I i) = Nat.card K ^ 3 := fun i => by
    rw [card_commV_of_nat (hreal i), Subgroup.card_bot, one_mul]
  have hUcard : Nat.card (commV L) = Nat.card K ^ 3 * Nat.card K ^ 3 := by
    rw [← hU2, cbs_card_sup_of_inf_eq_bot hdisj, hIcard, hIcard]
  have hDK : Nat.card K ^ 2 ≤ Nat.card D := by
    have h1 := Subgroup.relIndex_mul_card (fixV D) (commV L)
    have h2 := (relIndex_fixV_le_index D (commV L)).trans (B42A57.index_fixV_le hD.1)
    have hpos : 0 < Nat.card K ^ 2 * Nat.card K ^ 2 :=
      Nat.mul_pos (pow_pos Nat.card_pos _) (pow_pos Nat.card_pos _)
    have h4 : Nat.card K ^ 3 * Nat.card K ^ 3 ≤
        (fixV D).relIndex (commV L) * (Nat.card K ^ 2 * Nat.card K ^ 2) := by
      rw [← hUcard, ← h1]
      exact Nat.mul_le_mul_left _ hF
    have h5 : Nat.card K ^ 2 * (Nat.card K ^ 2 * Nat.card K ^ 2) ≤
        (fixV D).relIndex (commV L) * (Nat.card K ^ 2 * Nat.card K ^ 2) := by
      calc Nat.card K ^ 2 * (Nat.card K ^ 2 * Nat.card K ^ 2)
          = Nat.card K ^ 3 * Nat.card K ^ 3 := by ring
        _ ≤ _ := h4
    exact (Nat.le_of_mul_le_mul_right h5 hpos).trans h2
  refine hasGood_of_offender_le hW hD (GroupTheory.commV_mono_g7m hDL) ?_
  calc Nat.card ↥(fixV D ⊓ commV L) ≤ Nat.card K ^ 2 * Nat.card K ^ 2 := hF
    _ = (Nat.card K ^ 2) ^ 2 := by ring
    _ ≤ Nat.card D ^ 2 := Nat.pow_le_pow_left hDK 2

end CFSG.Quasithin.B513N
