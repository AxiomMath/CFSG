module

public import CFSG.ClassicalInvolution.ModelFacts.StandardPairDichotomyExcA2F4Factor
public import CFSG.ClassicalInvolution.ModelFacts.StandardPairDichotomyExcA2F4Stab

public section

namespace CFSG.ClassicalInvolution.ModelFacts.Levi

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.LieType.AlgebraicGroups CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

section Descent

variable {k : Type} [Field k]

theorem exists_h1_fixed_conj_F4 (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (hp2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) {δ : Fin (Tag.rank .F4) → ℤ} (hδ : IsPartnerF4 δ)
    {y v : ModGL .F4 k} (hv : v ∈ h1F4 k) (hFy : entrywiseFrobGL .F4 k p e y = y)
    (hvy : v * y * v⁻¹ = signDiagF4 k δ)
    (hu : entrywiseFrobGL .F4 k p e v * v⁻¹ ∈ parabolicLevi .F4 k JF4) :
    ∃ h ∈ h1F4 k, entrywiseFrobGL .F4 k p e h = h ∧ h * y * h⁻¹ = signDiagF4 k δ := by
  classical
  obtain ⟨hδr, hl, hδθ⟩ := hδ
  have hchar : ringChar k ≠ 2 := by rw [ringChar.eq k p]; exact hp2
  have hk2 : (-1 : kˣ) ≠ 1 := fun h =>
    Ring.neg_one_ne_one_of_char_ne_two hchar (by simpa using congrArg Units.val h)
  obtain ⟨c, hc⟩ := exists_unit_pow_ne_one (k := k) 8
  set a' := pairDiagF4 δ c with ha'
  set d := rootDiagUnit .F4 (corootDiagF4 δ (-1 : kˣ)) with hd
  set db := rootDiagUnit .F4 (corootDiagF4 thetaF4 c) with hdb
  have hvy' : v * y * v⁻¹ = d := hvy
  have hsign : ∀ i, corootDiagF4 δ (-1 : kˣ) i = (1 : kˣ) ∨ corootDiagF4 δ (-1 : kˣ) i = -1 :=
    fun i => by
      rcases Int.even_or_odd (iform δ (Pi.single i 1) / 2) with h | h
      · left; exact h.neg_one_zpow
      · right; exact h.neg_one_zpow
  have hFd : entrywiseFrobGL .F4 k p e d = d := LieType.AlgebraicGroups.entrywiseFrobGL_rootDiagUnit p e hsign
  have hker : ∀ σ ∈ kernelRoots (rootCharHom a'), IsRoot .F4 σ ∧ iform thetaF4 σ = 0 ∧
      rootChar (corootDiagF4 δ (-1 : kˣ)) σ = 1 := by
    intro σ hσ
    obtain ⟨hσr, hσ1⟩ := hσ
    obtain ⟨h1, h2⟩ := iform_eq_zero_of_rootChar_pairDiagF4_eq_one hδr hl hc hσr hσ1
    exact ⟨hσr, h1, by rw [rootChar_corootDiagF4 hδr hl]; exact h2⟩
  set M := torusGroup .F4 k ⊔ rootSpan .F4 k (kernelRoots (rootCharHom a')) with hM
  have hMd : ∀ m ∈ M, m * d * m⁻¹ = d := by
    have hle : M ≤ Subgroup.centralizer {d} := by
      refine sup_le (fun t ht => ?_) ?_
      · exact Subgroup.mem_centralizer_singleton_iff.2
          (rootDiagUnit_mul_comm_of_mem_torusGroup _ ht).symm
      · exact rootSpan_le_centralizer (corootDiagF4 δ (-1 : kˣ))
          (fun σ hσ => ⟨(hker σ hσ).1, (hker σ hσ).2.2⟩)
    intro m hm
    have := Subgroup.mem_centralizer_singleton_iff.1 (hle hm)
    rw [mul_inv_eq_iff_eq_mul]
    exact this
  have hMJ : M ≤ parabolicLevi .F4 k JF4 := by
    refine sup_le (torusGroup_le_parabolicLevi JF4) ?_
    refine iSup₂_le fun σ hσ => rootSubgroup_le_parabolicLevi' ?_
    exact mem_parabolicRoots_F4 (hker σ hσ).1 (hker σ hσ).2.1
  have hlang : ∀ u ∈ M, ∃ m ∈ M, u = m⁻¹ * entrywiseFrobGL .F4 k p e m :=
    fun u hu => exists_eq_inv_mul_frob_torus_sup_rootSpan p he (rootCharHom a') hu
  have hFvM : entrywiseFrobGL .F4 k p e v * v⁻¹ ∈ M := by
    set u := entrywiseFrobGL .F4 k p e v * v⁻¹ with hudef
    have hF : entrywiseFrobGL .F4 k p e v * y * (entrywiseFrobGL .F4 k p e v)⁻¹ = d := by
      have := congrArg (entrywiseFrobGL .F4 k p e) hvy'
      rw [map_mul, map_mul, map_inv, hFy, hFd] at this
      exact this
    have hud : d * u = u * d := by
      have hy' : v⁻¹ * d * v = y := by rw [← hvy']; group
      have h1 : u * d * u⁻¹ = d := by
        calc u * d * u⁻¹ = entrywiseFrobGL .F4 k p e v * (v⁻¹ * d * v) *
              (entrywiseFrobGL .F4 k p e v)⁻¹ := by rw [hudef]; group
          _ = d := by rw [hy', hF]
      calc d * u = (u * d * u⁻¹) * u := by rw [h1]
        _ = u * d := by group
    have hub : db * u = u * db := rootDiagUnit_corootDiagF4_comm_levi c hu
    have hmem : u ∈ toralCentralizer .F4 k a' := by
      rw [mem_toralCentralizer]
      refine ⟨parabolicSubgroup_le_adjointGroup _ _ _
        (parabolicLevi_le_parabolicSubgroup JF4 hu), ?_⟩
      have hmul : rootDiagUnit .F4 a' = d * db := rootDiagUnit_mul _ _
      rw [mul_inv_eq_iff_eq_mul, hmul]
      calc d * db * u = d * (db * u) := by group
        _ = d * (u * db) := by rw [hub]
        _ = (d * u) * db := by group
        _ = (u * d) * db := by rw [hud]
        _ = u * (d * db) := by group
    exact toralCentralizer_le_toralRootGroup a'
      (fun w hw => rootCharStabilizer_pairDiagF4_le_partner hk2 ⟨hδr, hl, hδθ⟩ hc hw) hmem
  obtain ⟨m, hm, hFix, hconj⟩ := exists_fixed_conj (entrywiseFrobGL .F4 k p e) hvy' hMd hlang hFvM
  exact ⟨m * v, mul_mem (levi_le_h1F4 (hMJ hm)) hv, hFix, hconj⟩

end Descent

end CFSG.ClassicalInvolution.ModelFacts.Levi
