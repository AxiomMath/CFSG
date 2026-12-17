module

public import Certificates.Certificate12950

public section

namespace CFSG.RankThree.PartTwo.Sec21

open Matrix

theorem reflCensus_normVec : ∀ k : Fin 40, ∀ b0 b1 b2 b3 : ZMod 3,
    ReflCheck (1 + vecMulVec (normVec k) ![b0, b1, b2, b3]) := by
  intro k
  fin_cases k
  exacts [CertificateChecks.Batch12950.reflCensus_0_0, CertificateChecks.Batch12950.reflCensus_1_1, CertificateChecks.Batch12950.reflCensus_2_2, CertificateChecks.Batch12950.reflCensus_3_3, CertificateChecks.Batch12950.reflCensus_4_4, CertificateChecks.Batch12950.reflCensus_5_5,
    CertificateChecks.Batch12950.reflCensus_6_6, CertificateChecks.Batch12950.reflCensus_7_7, CertificateChecks.Batch12950.reflCensus_8_8, CertificateChecks.Batch12950.reflCensus_9_9, CertificateChecks.Batch12950.reflCensus_10_10, CertificateChecks.Batch12950.reflCensus_11_11,
    CertificateChecks.Batch12950.reflCensus_12_12, CertificateChecks.Batch12950.reflCensus_13_13, CertificateChecks.Batch12950.reflCensus_14_14, CertificateChecks.Batch12950.reflCensus_15_15, CertificateChecks.Batch12950.reflCensus_16_16, CertificateChecks.Batch12950.reflCensus_17_17,
    CertificateChecks.Batch12950.reflCensus_18_18, CertificateChecks.Batch12950.reflCensus_19_19, CertificateChecks.Batch12950.reflCensus_20_20, CertificateChecks.Batch12950.reflCensus_21_21, CertificateChecks.Batch12950.reflCensus_22_22, CertificateChecks.Batch12950.reflCensus_23_23,
    CertificateChecks.Batch12950.reflCensus_24_24, CertificateChecks.Batch12950.reflCensus_25_25, CertificateChecks.Batch12950.reflCensus_26_26, CertificateChecks.Batch12950.reflCensus_27_27, CertificateChecks.Batch12950.reflCensus_28_28, CertificateChecks.Batch12950.reflCensus_29_29,
    CertificateChecks.Batch12950.reflCensus_30_30, CertificateChecks.Batch12950.reflCensus_31_31, CertificateChecks.Batch12950.reflCensus_32_32, CertificateChecks.Batch12950.reflCensus_33_33, CertificateChecks.Batch12950.reflCensus_34_34, CertificateChecks.Batch12950.reflCensus_35_35,
    CertificateChecks.Batch12950.reflCensus_36_36, CertificateChecks.Batch12950.reflCensus_37_37, CertificateChecks.Batch12950.reflCensus_38_38, CertificateChecks.Batch12950.reflCensus_39_39]

theorem reflCheck_of_rankOne (a b : Fin 4 → ZMod 3) :
    ReflCheck (1 + vecMulVec a b) := by
  by_cases ha : a = 0
  · intro _ hne
    exact absurd (by rw [ha, zero_vecMulVec, add_zero]) hne
  · have hexists : ∀ a0 a1 a2 a3 : ZMod 3, ![a0, a1, a2, a3] ≠ 0 →
        ∃ k : Fin 40, ∃ s : ZMod 3, ![a0, a1, a2, a3] = s • normVec k :=
      CertificateChecks.Batch12950.normVec_exists_40
    have hae : a = ![a 0, a 1, a 2, a 3] := by
      ext i
      fin_cases i <;> rfl
    obtain ⟨k, s, hk⟩ := hexists (a 0) (a 1) (a 2) (a 3) (hae ▸ ha)
    have hsm : vecMulVec (s • normVec k) b = vecMulVec (normVec k) (s • b) := by
      ext i j
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hae, hk, hsm]
    have hbe : s • b = ![(s • b) 0, (s • b) 1, (s • b) 2, (s • b) 3] := by
      ext i
      fin_cases i <;> rfl
    rw [hbe]
    exact reflCensus_normVec k _ _ _ _

theorem checkDeriv_sound (𝒟 : Set Mat4) (hcl : ∀ M ∈ 𝒟, ∀ N ∈ 𝒟, M * N * M ∈ 𝒟) :
    ∀ (cert : List (ℕ × ℕ × ℕ)) (S : List ℕ), (∀ i ∈ S, reflAt i ∈ 𝒟) →
      checkDeriv S cert = true → ∀ i ∈ S ++ cert.map Prod.fst, reflAt i ∈ 𝒟 := by
  intro cert
  induction cert with
  | nil =>
    intro S hS _ i hi
    simp only [List.map_nil, List.append_nil] at hi
    exact hS i hi
  | cons p rest ih =>
    obtain ⟨m, a, b⟩ := p
    intro S hS hc i hi
    simp only [checkDeriv, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ha, hb⟩, hm⟩, hrest⟩ := hc
    have hmD : reflAt m ∈ 𝒟 := hm ▸ hcl _ (hS a ha) _ (hS b hb)
    have hS' : ∀ j ∈ m :: S, reflAt j ∈ 𝒟 := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hmD
      · exact hS j hj
    have key := ih (m :: S) hS' hrest
    simp only [List.map_cons, List.mem_append, List.mem_cons] at hi
    rcases hi with hi | rfl | hi
    · exact hS i hi
    · exact hmD
    · exact key i (List.mem_append_right _ hi)


theorem g648a_max :
    ∀ i ∈ List.range 45, (∀ j ∈ g648aL, CompatAt i j) → i ∈ g648aL := by
  intro i hi
  have hi' : i < 45 := List.mem_range.mp hi
  by_cases h0 : i < 9
  · exact CertificateChecks.Batch12950.g648a_max_0_47 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 18
  · exact CertificateChecks.Batch12950.g648a_max_1_48 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 27
  · exact CertificateChecks.Batch12950.g648a_max_2_49 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 36
  · exact CertificateChecks.Batch12950.g648a_max_3_50 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact CertificateChecks.Batch12950.g648a_max_4_51 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem g648b_max :
    ∀ i ∈ List.range 45, (∀ j ∈ g648bL, CompatAt i j) → i ∈ g648bL := by
  intro i hi
  have hi' : i < 45 := List.mem_range.mp hi
  by_cases h0 : i < 9
  · exact CertificateChecks.Batch12950.g648b_max_0_52 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 18
  · exact CertificateChecks.Batch12950.g648b_max_1_53 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 27
  · exact CertificateChecks.Batch12950.g648b_max_2_54 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 36
  · exact CertificateChecks.Batch12950.g648b_max_3_55 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact CertificateChecks.Batch12950.g648b_max_4_56 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem s5a_max : ∀ i ∈ List.range 45, (∀ j ∈ s5aL, CompatAt i j) →
    i ∈ s5aL ∨ i ∈ s5aExt.map Prod.fst := by
  intro i hi
  have hi' : i < 45 := List.mem_range.mp hi
  by_cases h0 : i < 9
  · exact CertificateChecks.Batch12950.s5a_max_0_60 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 18
  · exact CertificateChecks.Batch12950.s5a_max_1_61 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 27
  · exact CertificateChecks.Batch12950.s5a_max_2_62 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 36
  · exact CertificateChecks.Batch12950.s5a_max_3_63 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact CertificateChecks.Batch12950.s5a_max_4_64 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem s5b_max : ∀ i ∈ List.range 45, (∀ j ∈ s5bL, CompatAt i j) →
    i ∈ s5bL ∨ i ∈ s5bExt.map Prod.fst := by
  intro i hi
  have hi' : i < 45 := List.mem_range.mp hi
  by_cases h0 : i < 9
  · exact CertificateChecks.Batch12950.s5b_max_0_66 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 18
  · exact CertificateChecks.Batch12950.s5b_max_1_67 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 27
  · exact CertificateChecks.Batch12950.s5b_max_2_68 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 36
  · exact CertificateChecks.Batch12950.s5b_max_3_69 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact CertificateChecks.Batch12950.s5b_max_4_70 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)


end CFSG.RankThree.PartTwo.Sec21
