module

public import CFSG.HardMathSupport.Solomon.Coordinator.I23_16Defs
public import CFSG.HardMathSupport.Solomon.Coordinator.I23_26SCL3
public import CFSG.HardMathSupport.Solomon.Coordinator.I18_3Bridge

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54Ns

theorem bglFieldGenerationWithXThree_of_pair (hA : BGLFieldPairGeneration)
    (hO : BGLFieldGenerationWithXOffEps) : BGLFieldGenerationWithXThree := by
  intro K _ _ hq hT f x hf hf1 hf3 hx hx1 hx3 hc
  by_cases hE : IsLThreeEpsBar (K ⧸ Subgroup.center K)
  · have h := hA K hq hE f x hf hf1 hf3 hx hx1 hx3 hc
    refine h.trans (le_sup_of_le_right (sup_le ?_ ?_))
    · refine (Lemma210Ns.K1a_layer_le 3 _).trans ?_
      refine le_iSup₂_of_le 0 (by norm_num) ?_
      simp
    · refine (Lemma210Ns.K1a_layer_le 3 _).trans ?_
      refine le_iSup₂_of_le 1 (by norm_num) ?_
      simp
  · exact hO K hq hT hE f x hf hf1 hf3 hx hx1 hx3 hc

theorem i2316_card_comap {K B : Type*} [Group K] [Group B] (ρ : B →* MulAut K)
    (T : Subgroup (MulAut K)) (hT : T ≤ ρ.range) :
    Nat.card (T.comap ρ) = Nat.card ρ.ker * Nat.card T := by
  let g : ↥(T.comap ρ) →* MulAut K := ρ.comp (T.comap ρ).subtype
  have hrange : g.range = T := by
    ext α
    constructor
    · rintro ⟨⟨b, hb⟩, rfl⟩
      exact hb
    · intro hα
      obtain ⟨b, hb⟩ := hT hα
      exact ⟨⟨b, by simpa [hb] using hα⟩, hb⟩
  have hle : ρ.ker ≤ T.comap ρ := fun b hb => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hb]
    exact T.one_mem
  have hker : g.ker = ρ.ker.subgroupOf (T.comap ρ) := by
    ext x
    rfl
  have h1 := Subgroup.card_ker_mul_card_range g
  rw [hrange, hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
  exact h1.symm

theorem i2316_fixed_comap {K B : Type*} [Group K] [Group B] (ρ : B →* MulAut K)
    {y : MulAut K} (hy : y ∈ ρ.range) :
    fixedSubgroup ρ ((Subgroup.zpowers y).comap ρ) = Lemma512Ns.fixedSub y := by
  obtain ⟨b, hb⟩ := hy
  ext k
  constructor
  · intro h
    have hbm : b ∈ (Subgroup.zpowers y).comap ρ := by
      rw [Subgroup.mem_comap, hb]
      exact Subgroup.mem_zpowers y
    have := h b hbm
    rw [hb] at this
    exact this
  · intro h e he
    have hst : y ∈ MulAction.stabilizer (MulAut K) k := by
      rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
      exact h
    have hz : Subgroup.zpowers y ≤ MulAction.stabilizer (MulAut K) k :=
      Subgroup.zpowers_le.2 hst
    have := hz (Subgroup.mem_comap.1 he)
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def] at this
    exact this

theorem input23_16Three_of_withX (hW : BGLFieldGenerationWithXThree) (hS : Field3Structure) :
    Input23_16Three := by
  intro K _ _ hq hT B _ _ ρ hBel ⟨H, hcardH, hHf⟩
  obtain ⟨hF1, hF3⟩ := hS K hq hT
  have hp : Nat.Prime 3 := Nat.prime_three
  have hF2 : ∀ α : MulAut K, IsFieldAutThree α → IsInnDiagThree α → α = 1 := fun α h1 h2 =>
    LocalBalance.AutL3.input7_fieldInnDiag_holds K hq α h1 h2
  obtain ⟨k, hk⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hBel
  have hkB : Nat.card B = 3 ^ k := by rwa [Subgroup.card_top] at hk
  have hrankTop : CFSG.Open.pRank 3 (⊤ : Subgroup B) = k := pRank_eq_of_card hp hBel hk
  have hrk : ∀ E : Subgroup B, Nat.card B = 3 * Nat.card E →
      CFSG.Open.pRank 3 (⊤ : Subgroup B) - 1 ≤ CFSG.Open.pRank 3 E := by
    intro E hE
    have hEel : IsElemAbelian 3 E := RankThree.PartTwo.Sec5.isElemAbelian_of_le hBel le_top
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, pow_zero] at hkB
        have := Nat.card_pos (α := ↥E)
        omega
      · exact h0
    have hEc : Nat.card E = 3 ^ (k - 1) := by
      have h3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hkB] at hE
      omega
    rw [pRank_eq_of_card hp hEel hEc, hrankTop]
  have hmem : ∀ E : Subgroup B, Nat.card B = 3 * Nat.card E → fixedSubgroup ρ E ≤
      ⨆ (E : Subgroup B)
        (_ : CFSG.Open.pRank 3 (⊤ : Subgroup B) - 1 ≤ CFSG.Open.pRank 3 E), fixedSubgroup ρ E :=
    fun E hE => le_iSup₂_of_le E (hrk E hE) le_rfl
  have hB3 : ∀ b : B, b ^ 3 = 1 := fun b => hBel.2 b (Subgroup.mem_top b)
  have hBcomm : ∀ a b : B, a * b = b * a := fun a b =>
    StandardType.a8nr_comm_of_mem hBel (Subgroup.mem_top a) (Subgroup.mem_top b)
  by_cases htriv : ∀ h ∈ H, ρ h = 1
  · refine le_trans ?_ (hmem H hcardH)
    intro k _ e he
    rw [htriv e he]
    rfl
  push Not at htriv
  obtain ⟨h0, hh0, hρ0⟩ := htriv
  set f : MulAut K := ρ h0 with hfdef
  have hf : IsFieldAutThree f := hHf h0 hh0
  have hf3 : f ^ 3 = 1 := by rw [hfdef, ← map_pow, hB3, map_one]
  set A : Subgroup (MulAut K) := ρ.range with hA
  have hAel : IsElemAbelian 3 A := by
    refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
    · obtain ⟨a', ha⟩ := a.2
      obtain ⟨b', hb⟩ := b.2
      apply Subtype.ext
      show (a : MulAut K) * b = b * a
      rw [← ha, ← hb, ← map_mul, ← map_mul, hBcomm]
    · obtain ⟨x', rfl⟩ := hx
      rw [← map_pow, hB3, map_one]
  set Hb : Subgroup (MulAut K) := H.map ρ with hHb
  have hHbel : IsElemAbelian 3 Hb :=
    RankThree.PartTwo.Sec5.isElemAbelian_of_le hAel (by rintro _ ⟨h, -, rfl⟩; exact ⟨h, rfl⟩)
  have hHbf : ∀ α ∈ Hb, IsFieldAutThree α := by
    rintro _ ⟨h, hh, rfl⟩
    exact hHf h hh
  have hHbcard : Nat.card Hb ≤ 3 := hF3 Hb hHbel hHbf
  have hfHb : f ∈ Hb := ⟨h0, hh0, rfl⟩
  have hHb3 : Nat.card Hb = 3 := by
    obtain ⟨j, hj⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hHbel
    have hj1 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, Subgroup.card_eq_one] at hj
      exact hρ0 (Subgroup.mem_bot.1 (hj ▸ hfHb))
    have : 3 ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hj1)
    have h2 : 3 ^ j ≤ 3 := hj ▸ hHbcard
    have : j = 1 := by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 3) (le_antisymm (by simpa using h2) (by simpa using ‹3 ^ 1 ≤ 3 ^ j›) : 3 ^ j = 3 ^ 1)
      exact this
    rw [hj, this]
    norm_num
  by_cases hcyc : ∀ b : B, ρ b ∈ Hb
  ·
    have hAHb : A = Hb := le_antisymm (by rintro _ ⟨b, rfl⟩; exact hcyc b)
      (by rintro _ ⟨h, -, rfl⟩; exact ⟨h, rfl⟩)
    have hcardZ := Subgroup.card_ker_mul_card_range ρ
    have hAcard : Nat.card ρ.range = 3 := by rw [← hA, hAHb]; exact hHb3
    rw [hAcard] at hcardZ
    refine le_trans ?_ (hmem ρ.ker (by omega))
    intro k _ e he
    rw [MonoidHom.mem_ker.1 he]
    rfl
  push Not at hcyc
  obtain ⟨b0, hb0⟩ := hcyc
  have hindexH : H.index = 3 := by
    have := Subgroup.card_mul_index H
    have hHpos : 0 < Nat.card H := Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_left hHpos ?_
    rw [this, hcardH, mul_comm]
  set f' : B →* ↥A := ρ.rangeRestrict with hf'
  have hf's : Function.Surjective f' := ρ.rangeRestrict_surjective
  set H' : Subgroup ↥A := H.map f' with hH'
  have hH'card : Nat.card H' = Nat.card Hb := by
    have : H'.map A.subtype = Hb := by
      rw [hH', Subgroup.map_map]
      rfl
    rw [← this, Subgroup.card_map_of_injective A.subtype_injective]
  have hidx : H'.index ∣ 3 := hindexH ▸ Subgroup.index_map_dvd H hf's
  have hidx1 : H'.index ≠ 1 := by
    intro h1
    have htop : H' = ⊤ := Subgroup.index_eq_one.1 h1
    have : f' b0 ∈ H' := htop ▸ Subgroup.mem_top _
    obtain ⟨h, hh, hfh⟩ := this
    apply hb0
    refine ⟨h, hh, ?_⟩
    exact congrArg Subtype.val hfh
  have hidx3 : H'.index = 3 := by
    rcases (Nat.dvd_prime hp).1 hidx with h | h
    · exact absurd h hidx1
    · exact h
  have hAcard : Nat.card A = 9 := by
    have := Subgroup.card_mul_index H'
    rw [hidx3, hH'card, hHb3] at this
    omega
  have hcardZ : Nat.card B = Nat.card ρ.ker * 9 := by
    have := Subgroup.card_ker_mul_card_range ρ
    rw [← hA, hAcard] at this
    exact this.symm
  have hxex : ∃ x ∈ A, IsInnDiagThree x ∧ x ≠ 1 := by
    by_contra hno
    push Not at hno
    have hfield : ∀ α ∈ A, IsFieldAutThree α := by
      intro α hα
      have h3 : α ^ 3 = 1 := hAel.2 α hα
      rcases hF1 α h3 with hd | hfl
      · by_cases h1 : α = 1
        · rw [h1]; exact Or.inl rfl
        · exact absurd (hno α hα hd) h1
      · exact hfl
    have := hF3 A hAel hfield
    omega
  obtain ⟨x, hxA, hxD, hx1⟩ := hxex
  have hx3 : x ^ 3 = 1 := hAel.2 x hxA
  have hfA : f ∈ A := ⟨h0, rfl⟩
  have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
    StandardType.a8nr_comm_of_mem hAel ha hb
  have hfx : f * x = x * f := hAcomm f hfA x hxA
  have hW' := hW K hq hT f x hf hρ0 hf3 hxD hx1 hx3 hfx
  have hx2 : x ^ 2 = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact hx3
  have hxinv : IsInnDiagThree x⁻¹ := i2326s_isInnDiagThree_inv hxD
  have hfxi : ∀ i < 3, f * x ^ i ≠ 1 := by
    intro i hi h
    interval_cases i
    · simp at h
      exact hρ0 h
    · simp at h
      have : f = x⁻¹ := eq_inv_of_mul_eq_one_left h
      exact hρ0 (hF2 f hf (this ▸ hxinv))
    · rw [hx2] at h
      have hfx' : f = x := by
        have := eq_inv_of_mul_eq_one_left h
        simpa using this
      exact hρ0 (hF2 f hf (hfx' ▸ hxD))
  have hhyper : ∀ y ∈ A, y ≠ 1 → y ^ 3 = 1 →
      Lemma512Ns.fixedSub y ≤ ⨆ (E : Subgroup B)
        (_ : CFSG.Open.pRank 3 (⊤ : Subgroup B) - 1 ≤ CFSG.Open.pRank 3 E), fixedSubgroup ρ E := by
    intro y hyA hy1 hy3
    have hord : orderOf y = 3 := orderOf_eq_prime hy3 hy1
    have hzA : Subgroup.zpowers y ≤ ρ.range := Subgroup.zpowers_le.2 hyA
    have hc := i2316_card_comap ρ _ hzA
    rw [Nat.card_zpowers, hord] at hc
    rw [← i2316_fixed_comap ρ hyA]
    exact hmem _ (by omega)
  refine hW'.trans (sup_le (hhyper x hxA hx1 hx3) (iSup₂_le fun i hi => ?_))
  have hyA : f * x ^ i ∈ A := A.mul_mem hfA (A.pow_mem hxA i)
  have hy3 : (f * x ^ i) ^ 3 = 1 := by
    have hcm : Commute f (x ^ i) := (Commute.pow_right (show Commute f x from hfx) i)
    rw [hcm.mul_pow, hf3, one_mul, ← pow_mul, mul_comm, pow_mul, hx3, one_pow]
  exact hhyper _ hyA (hfxi i hi) hy3

end CFSG.HardMathSupport.Solomon.Coordinator
