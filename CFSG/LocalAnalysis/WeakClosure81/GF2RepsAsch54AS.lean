module

public import CFSG.LocalAnalysis.WeakClosure81.GF2RepsAsch5Defs
public import CFSG.SignalizerFunctorTheorem.Nonsolvable.SolComponent.Radical
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique Subgroup

theorem innAutOf_normal (L₀ : Type) [Group L₀] : (innAutOf L₀).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ φ
    refine ⟨φ x, MulEquiv.ext fun y => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]

theorem centralizer_innAutOf_subgroupOf_eq_bot {L₀ : Type} [Group L₀] (hZ : center L₀ = ⊥)
    {A : Subgroup (MulAut L₀)} (hA : innAutOf L₀ ≤ A) :
    centralizer (((innAutOf L₀).subgroupOf A : Subgroup ↥A) : Set ↥A) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Subgroup.mem_centralizer_iff] at ha
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  refine eq_one_of_forall_commute_conj hZ fun s => ?_
  have hs : MulAut.conj s ∈ A := hA ⟨s, rfl⟩
  have h1 := ha ⟨MulAut.conj s, hs⟩ (Subgroup.mem_subgroupOf.mpr ⟨s, rfl⟩)
  exact (congrArg Subtype.val h1).symm

theorem solvableRadical_eq_bot_of_simple_normal {Q : Type} [Group Q] [Finite Q]
    {L : Subgroup Q} [L.Normal] (hLs : IsSimpleGroup ↥L) (hnab : ∃ a b : ↥L, a * b ≠ b * a)
    (hC : centralizer (L : Set Q) = ⊥) : CFSG.solvableRadical Q = ⊥ := by
  have := hLs
  have hL : CFSG.IsComponent L :=
    ⟨(CFSG.LocalCores.isQuasisimple_of_isSimpleGroup hnab).1,
      Subgroup.Normal.isSubnormal inferInstance⟩
  have hRs : Group.IsSolvable ↥(CFSG.solvableRadical Q) :=
    CFSG.SignalizerFunctorTheorem.Nonsolvable.isSolvable_solvableRadical
  have h := (CFSG.LocalCores.component_solvable_centralizer hRs
    (Subgroup.Normal.isSubnormal inferInstance)).1 L hL
  rw [eq_bot_iff, ← hC]
  rw [Subgroup.commutator_comm] at h
  exact (Subgroup.commutator_eq_bot_iff_le_centralizer).mp h

theorem perfectCore_top_le_of_isSolvable_quot {Q : Type} [Group Q] [Finite Q] (N : Subgroup Q)
    [N.Normal] (hq : Group.IsSolvable (Q ⧸ N)) : perfectCore (⊤ : Subgroup Q) ≤ N := by
  have := hq
  have h1 : perfectCore (⊤ : Subgroup (Q ⧸ N)) = ⊥ :=
    (isSolvable_iff_perfectCore_eq_bot _).mp inferInstance
  have h2 := map_perfectCore (QuotientGroup.mk' N) (⊤ : Subgroup Q)
  rw [Subgroup.map_top, MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective N),
    h1] at h2
  exact (QuotientGroup.ker_mk' N) ▸ (Subgroup.map_eq_bot_iff _).mp h2

end CFSG.LocalAnalysis.WeakClosure81

end
