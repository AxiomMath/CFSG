module

public import CFSG.RankThree.PartTwo.KFacts.L34Sylow

public section

namespace CFSG.OddStandard.SmallF3.Omega

open CFSG.RankThree.PartTwo.KFacts.L34 CFSG.LocalAnalysis.ComponentInitial.LinearFlag

theorem sec12S8Mod_conj3 {k : Type*} [Field k] (hk : Nat.card k = 4) {a b : projectiveSL 3 k}
    (ha : orderOf a = 3) (hb : orderOf b = 3) : IsConj a b := by
  have := CFSG.LocalAnalysis.ComponentInitial.LinearFieldFour.finite_of_card_eq_four hk
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha1 : a ≠ 1 := by rintro rfl; simp at ha
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have hpa : IsPGroup 3 (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha]; rfl)
  have hpb : IsPGroup 3 (Subgroup.zpowers b) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hb]; rfl)
  obtain ⟨Pa, hPa⟩ := hpa.exists_le_sylow
  obtain ⟨Pb, hPb⟩ := hpb.exists_le_sylow
  have hPa9 : Nat.card (Pa : Subgroup (projectiveSL 3 k)) = 9 := by
    rw [Sylow.card_eq_multiplicity, factorization_card hk]
    norm_num
  have hPb9 : Nat.card (Pb : Subgroup (projectiveSL 3 k)) = 9 := by
    rw [Sylow.card_eq_multiplicity, factorization_card hk]
    norm_num
  obtain ⟨ga, hga⟩ := exists_eq_map_conj_eZero hk hPa9
  obtain ⟨gb, hgb⟩ := exists_eq_map_conj_eZero hk hPb9
  have hya : ga⁻¹ * a * ga ∈ eZero k := by
    have hmem : a ∈ (Pa : Subgroup (projectiveSL 3 k)) := hPa (Subgroup.mem_zpowers a)
    rw [hga] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hyeq' : ga * y * ga⁻¹ = a := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hyeq
    have : ga⁻¹ * a * ga = y := by rw [← hyeq']; group
    rw [this]
    exact hy
  have hyb : gb⁻¹ * b * gb ∈ eZero k := by
    have hmem : b ∈ (Pb : Subgroup (projectiveSL 3 k)) := hPb (Subgroup.mem_zpowers b)
    rw [hgb] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hyeq' : gb * y * gb⁻¹ = b := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hyeq
    have : gb⁻¹ * b * gb = y := by rw [← hyeq']; group
    rw [this]
    exact hy
  have hya1 : ga⁻¹ * a * ga ≠ 1 := by
    intro h
    apply ha1
    calc a = ga * (ga⁻¹ * a * ga) * ga⁻¹ := by group
      _ = 1 := by rw [h]; group
  have hyb1 : gb⁻¹ * b * gb ≠ 1 := by
    intro h
    apply hb1
    calc b = gb * (gb⁻¹ * b * gb) * gb⁻¹ := by group
      _ = 1 := by rw [h]; group
  obtain ⟨n, -, hn⟩ := LocalAnalysis.RankThreeTheoremC.transitive_eZero hk hya hyb hya1 hyb1
  rw [isConj_iff]
  refine ⟨gb * n * ga⁻¹, ?_⟩
  calc gb * n * ga⁻¹ * a * (gb * n * ga⁻¹)⁻¹
      = gb * (n * (ga⁻¹ * a * ga) * n⁻¹) * gb⁻¹ := by group
    _ = gb * (gb⁻¹ * b * gb) * gb⁻¹ := by rw [hn]
    _ = b := by group

end CFSG.OddStandard.SmallF3.Omega
