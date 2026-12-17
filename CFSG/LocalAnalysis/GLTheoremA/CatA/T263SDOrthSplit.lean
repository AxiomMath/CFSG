module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.T263DXGlue
public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.HardMathSupport.Solomon.Coordinator.InndiagProxy
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LieType.SeitzGeneration.SubfieldPairSUPhan
public import CFSG.LocalAnalysis.GLTheoremA.CatA.T263DXQuasi

public section

namespace CFSG.LocalAnalysis.GLTheoremA.T263.SD

open CFSG.Open CFSG.LocalAnalysis.GLTheoremA.T263.DX
open scoped commutatorElement Pointwise

section Split

variable {G : Type*} [Group G]

theorem sdo_mem_iSup_split {ι : Type*} (F : ι → Subgroup G)
    (hcomm : ∀ i j, i ≠ j → ∀ u ∈ F i, ∀ v ∈ F j, u * v = v * u) (i : ι) {g : G}
    (hg : g ∈ ⨆ k, F k) :
    ∃ c ∈ F i, ∃ c' ∈ Subgroup.centralizer (F i : Set G), g = c * c' := by
  set T : Subgroup G := ⨆ k, ⨆ (_ : k ≠ i), F k with hTdef
  have hT : T ≤ Subgroup.centralizer (F i : Set G) := by
    refine iSup₂_le fun k hk => ?_
    intro v hv
    rw [Subgroup.mem_centralizer_iff]
    intro u hu
    exact hcomm i k (Ne.symm hk) u hu v hv
  have hsup : (⨆ k, F k) ≤ F i ⊔ T := by
    refine iSup_le fun k => ?_
    by_cases hki : k = i
    · subst hki
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le k hki le_rfl)
  have hmul := Subgroup.coe_mul_of_right_le_normalizer_left (F i) T
    (hT.trans (Subgroup.centralizer_le_normalizer _))
  have hg' : g ∈ (F i : Set G) * (T : Set G) := by
    rw [← hmul]
    exact hsup hg
  obtain ⟨c, hc, t, ht, rfl⟩ := hg'
  exact ⟨c, hc, t, hT ht, rfl⟩

end Split

section Transport

variable {G : Type*} [Group G]

end Transport

end CFSG.LocalAnalysis.GLTheoremA.T263.SD

end
