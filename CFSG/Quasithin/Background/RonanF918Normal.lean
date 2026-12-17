module

public import CFSG.Quasithin.Background.F7Basic
public import CFSG.Quasithin.Vol2.Ch1Comm

public section

namespace CFSG.Quasithin.RonanF918

open CFSG.Open CFSG.LieType.BorelTits CFSG.QuasithinUnique CFSG.Quasithin.F7
open CFSG.Quasithin
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [Finite G] {T H K : Subgroup G}

omit [Finite G] in
theorem self_mem_conjSubgroupsBy (K H : Subgroup G) : K ∈ conjSubgroupsBy H K :=
  ⟨1, H.one_mem, (LocalAnalysis.WeakClosure81.NGM.map_conj_eq_self_iff.mpr (Subgroup.one_mem _)).symm⟩

theorem conjClosure_K_T_eq_conjClosure_K_H (hH : SQTKGroup ↥H) (hA37 : A37ForSQTK)
    (hA38 : A38ForSQTK) (hKc : K ∈ cComp H) (hT : IsSylowTwoOf T H) :
    conjClosure K T = conjClosure K H := by
  have hKH : K ≤ H := le_of_mem_cComp hKc
  have hTH : T ≤ H := hT.1
  refine le_antisymm (conjClosure_mono le_rfl hTH) ?_
  have hQ : SQTKHyp (↥H ⧸ CFSG.pCore 2 ↥H) := SQTKHyp.of_sqtkGroup ↥H hH
  rcases lemma_1_2_1_three_of_a3_sq (hA37 _ hQ) (hA38 _ hQ) hKc with hnorm | ⟨hncard, -⟩
  · have hKN : H ≤ Subgroup.normalizer (K : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hKH).mp hnorm
    refine conjClosure_le fun h hh z hz => ?_
    exact le_conjClosure K T ((Subgroup.mem_normalizer_iff.mp (hKN hh) z).mp hz)
  · obtain ⟨t, ht, htK⟩ := H13.A5.exists_not_mem_normalizer_of_ncard_two hT hncard
    have hKt : K.map (MulAut.conj t).toMonoidHom ≤ conjClosure K T := by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_conjClosure ht hz
    obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.mp hncard
    have hKmem := self_mem_conjSubgroupsBy K H
    have htmem : K.map (MulAut.conj t).toMonoidHom ∈ conjSubgroupsBy H K := ⟨t, hTH ht, rfl⟩
    have hne : K.map (MulAut.conj t).toMonoidHom ≠ K := fun he => htK (LocalAnalysis.WeakClosure81.NGM.map_conj_eq_self_iff.mp he)
    have hΩ : conjSubgroupsBy H K = {K, K.map (MulAut.conj t).toMonoidHom} := by
      refine (Set.eq_of_subset_of_ncard_le ?_ (by rw [hncard, Set.ncard_pair hne.symm])
        (Set.toFinite _)).symm
      rintro _ (rfl | rfl)
      · exact hKmem
      · exact htmem
    refine conjClosure_le fun h hh z hz => ?_
    have hmem : K.map (MulAut.conj h).toMonoidHom ∈ conjSubgroupsBy H K := ⟨h, hh, rfl⟩
    rw [hΩ] at hmem
    have hz' : h * z * h⁻¹ ∈ K.map (MulAut.conj h).toMonoidHom := ⟨z, hz, by simp [MulAut.conj_apply]⟩
    rcases Set.mem_insert_iff.mp hmem with he | he
    · rw [he] at hz'
      exact le_conjClosure K T hz'
    · rw [Set.mem_singleton_iff.mp he] at hz'
      exact hKt hz'

theorem H_le_normalizer_K₀ (hH : SQTKGroup ↥H) (hA37 : A37ForSQTK) (hA38 : A38ForSQTK)
    (hKc : K ∈ cComp H) (hT : IsSylowTwoOf T H) :
    H ≤ Subgroup.normalizer (conjClosure K T : Set G) := by
  rw [conjClosure_K_T_eq_conjClosure_K_H hH hA37 hA38 hKc hT]
  exact le_normalizer_conjClosure K H

end CFSG.Quasithin.RonanF918
