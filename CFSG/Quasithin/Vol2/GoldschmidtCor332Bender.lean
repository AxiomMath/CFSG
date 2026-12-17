module

public import CFSG.StronglyEmbedded.BenderUnitaryBorel
public import CFSG.Quasithin.Vol2.GoldschmidtCor332Gen
import CFSG.Adapters.QiuzhenLegacy.BenderSuzuki.BenderLinearBorel
import CFSG.Adapters.QiuzhenLegacy.BenderSuzuki.BenderSuzukiBorel
import CFSG.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.Quasithin.H13.Cor332

open CFSG.Open CFSG.LieType.BorelTits
open scoped MatrixGroups

variable {G : Type*} [Group G] [Finite G]

theorem normalizer_le_of_stronglyEmbedded {T : Sylow 2 G}
    (hSE : fusionStronglyEmbedded (Subgroup.normalizer ((T : Subgroup G) : Set G)))
    {U : Subgroup G} (hU : U ≠ ⊥) (hUT : U ≤ (T : Subgroup G)) :
    Subgroup.normalizer (U : Set G) ≤ Subgroup.normalizer ((T : Subgroup G) : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro g hg
  by_contra hgB
  obtain ⟨-, -, hodd⟩ := hSE
  have hgodd := hodd g hgB
  set B := Subgroup.normalizer ((T : Subgroup G) : Set G) with hB
  have hTB : (T : Subgroup G) ≤ B := Subgroup.le_normalizer
  have hUle : U ≤ B ⊓ B.map (MulAut.conj g⁻¹).toMonoidHom := by
    intro u hu
    refine ⟨hTB (hUT hu), Subgroup.mem_map.mpr ⟨g * u * g⁻¹, ?_, ?_⟩⟩
    · exact hTB (hUT ((Subgroup.mem_normalizer_iff.mp hg u).mp hu))
    · simp [mul_assoc]
  have hne : Nontrivial U := (Subgroup.nontrivial_iff_ne_bot U).mpr hU
  have hU2 : IsPGroup 2 U := T.isPGroup.to_le hUT
  obtain ⟨n, hn, hcard⟩ := hU2.nontrivial_iff_card.mp hne
  have hdvd : 2 ∣ Nat.card (B ⊓ B.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup G) :=
    (dvd_pow_self 2 hn.ne').trans (hcard ▸ Subgroup.card_dvd_of_le hUle)
  exact (Nat.not_even_iff_odd.mpr hgodd) (even_iff_two_dvd.mpr hdvd)


theorem twoLocalsSolvable_of_fusionBenderBorel {q k : ℕ} (hB : fusionBenderBorel G q k) :
    TwoLocalsSolvable G := by
  intro Q H hQ hQ2 hHQ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hQT⟩ := hQ2.exists_le_sylow
  obtain ⟨hSE, ⟨D, hDc, -, -, hTD⟩, -⟩ := hB T
  have hNB := normalizer_le_of_stronglyEmbedded hSE hQ hQT
  have hsolv := isSolvable_normalizer_of_sup T.isPGroup hDc hTD
  exact Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (hHQ.trans hNB))

theorem twoLocalsSolvable_of_fusionIsBenderGroup (hX : fusionIsBenderGroup G) :
    TwoLocalsSolvable G := by
  obtain ⟨q, k, hBB⟩ : ∃ q k : ℕ, fusionBenderBorel G q k := by
    rcases hX with ⟨f, hf, ⟨e⟩⟩ | ⟨f, hf, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩
    · have : Finite PSL(2, GaloisField 2 f) := Finite.of_equiv G e.toEquiv
      exact ⟨2 ^ f, 1, (bender_psl2_borel_full f hf).map_mulEquiv e.symm⟩
    · have : Finite (PSU3 2 f) := Finite.of_equiv G e.toEquiv
      exact ⟨2 ^ f, 3, (bender_psu3_borel_full f hf).map_mulEquiv e.symm⟩
    · have : Finite (Sz a) := Finite.of_equiv G e.toEquiv
      exact ⟨2 ^ (2 * a + 1), 2, (bender_suzuki_borel_full a ha).map_mulEquiv e.symm⟩
  exact twoLocalsSolvable_of_fusionBenderBorel hBB

end CFSG.Quasithin.H13.Cor332
