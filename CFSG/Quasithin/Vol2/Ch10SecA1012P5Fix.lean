module

public import CFSG.Quasithin.Vol2.Ch10SecATorusA
public import CFSG.Quasithin.Vol2.Ch10SecA1012P5VecAux
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecA

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.H13 CFSG.QuasithinUnique

variable {G : Type} [Group G] [Finite G] {T L I : Subgroup G}

theorem exists_mem_centralizer_of_fsuCVM_eq_bot (hyp : Ch10.Hyp10 G T L I)
    (hC0 : fsuCVM T L I = ⊥) :
    ∃ v ∈ fsuUL T L I, v ∉ fsuCVM T L I ∧
      v ∈ Subgroup.centralizer ((T ⊓ L : Subgroup G) : Set G) := by
  have hLU : L ≤ Subgroup.normalizer (fsuUL T L I : Set G) :=
    A5.le_normalizer_commutator ((le_fsuL0 T L).trans (fsuL0_le_normalizer_fsuVM T L I))
      Subgroup.le_normalizer
  have hP : IsPGroup 2 ↥(T ⊓ Subgroup.normalizer (fsuUL T L I : Set G)) :=
    hyp.fsu.sylow.1.to_le inf_le_left
  have hUP : fsuUL T L I ≤ T ⊓ Subgroup.normalizer (fsuUL T L I : Set G) :=
    le_inf ((fsuUL_le_fsuVM T L I).trans (fsuVM_le_T hyp)) Subgroup.le_normalizer
  obtain ⟨v, hvU, hv1, hvC⟩ :=
    exists_ne_one_mem_centralizer hP hUP inf_le_right (commutator_fsuVM_ne_bot hyp.fsu)
  refine ⟨v, hvU, by rw [hC0, Subgroup.mem_bot]; exact hv1, ?_⟩
  exact Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (inf_le_inf_left T hLU)) hvC

theorem isSylowTwoOf_autOn_inf (hyp : Ch10.Hyp10 G T L I) :
    IsSylowTwoOf (autOn (T ⊓ L) (fsuUL T L I)) (autOn L (fsuUL T L I)) := by
  have hloc := hyp.fsu.maximal.1
  have hLU : L ≤ Subgroup.normalizer (fsuUL T L I : Set G) :=
    A5.le_normalizer_commutator ((le_fsuL0 T L).trans (fsuL0_le_normalizer_fsuVM T L I))
      Subgroup.le_normalizer
  have hsylTL := isSylowTwoOf_inf hloc
  refine ⟨A4.autOn_mono inf_le_right, H13.autOn_isPGroup hsylTL.2.1, ?_⟩
  rw [autOn_subgroupOf_eq_map (W := fsuUL T L I) (inf_le_right : T ⊓ L ≤ L) hLU]
  exact fun h => hsylTL.2.2 (h.trans (Subgroup.index_map_dvd _ (autOnHomOf_surjective hLU)))

theorem conjAct_mem_autOn_of_mem_fsuL0 (h37 : Vol2Native.A37ForSQTKCat)
    (h38 : Vol2Native.A38ForSQTKCat) (hyp : Ch10.Hyp10 G T L I) {y : G} (hyL0 : y ∈ fsuL0 T L)
    (hyU : y ∈ Subgroup.normalizer (fsuUL T L I : Set G)) :
    conjAct (fsuUL T L I) ⟨y, hyU⟩ ∈ autOn L (fsuUL T L I) := by
  obtain ⟨l, hlL, hl⟩ := exists_mem_autOn_of_mem_fsuL0 h37 h38 hyp hyL0
  have hLU : L ≤ Subgroup.normalizer (fsuUL T L I : Set G) :=
    A5.le_normalizer_commutator ((le_fsuL0 T L).trans (fsuL0_le_normalizer_fsuVM T L I))
      Subgroup.le_normalizer
  have hφl : conjAct (fsuUL T L I) ⟨y, hyU⟩ = conjAct (fsuUL T L I) ⟨l, hLU hlL⟩ := by
    ext u
    rw [Ch4.G2Ru.conjAct_apply_coe, Ch4.G2Ru.conjAct_apply_coe]
    exact hl u u.2
  exact mem_autOn_iff'.mpr ⟨_, hlL, hφl.symm⟩

end CFSG.Quasithin.Vol2.Ch10.SecA
