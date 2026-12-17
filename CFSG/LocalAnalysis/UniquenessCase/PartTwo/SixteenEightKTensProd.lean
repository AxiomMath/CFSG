module

public import CFSG.Open.Defs
import CFSG.Quasithin.Background.F918V5GComp
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.Assembly.Subnormal

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open Subgroup

theorem s16k_components_conj {A : Type} [Group A] [Finite A] {M K : Subgroup A} {g : A}
    (hK : IsComponentOf K M) (hg : g ∈ M)
    (hne : K ≠ K.map (MulAut.conj g).toMonoidHom) (hs : IsSimpleGroup ↥K) :
    IsComponentOf (K.map (MulAut.conj g).toMonoidHom) M ∧
      (∀ x ∈ K, ∀ y ∈ K.map (MulAut.conj g).toMonoidHom, x * y = y * x) ∧
      Nonempty (↥(K ⊔ K.map (MulAut.conj g).toMonoidHom) ≃*
        ↥K × ↥(K.map (MulAut.conj g).toMonoidHom)) := by
  have hK' : IsComponentOf (K.map (MulAut.conj g).toMonoidHom) M :=
    CGT.Foote82.BranchAAux.isComponentOf_conj hK hg
  have hcomm : ∀ x ∈ K, ∀ y ∈ K.map (MulAut.conj g).toMonoidHom, x * y = y * x :=
    (CFSG.Quasithin.F918V5G.isComponentOf_eq_or_commute hK hK').resolve_left hne
  have hp : ⁅K, K⁆ = K :=
    Subgroup.isPerfect_iff.1 (Group.isPerfect_def.2 hK.2.2.1)
  have hcomm0 : ⁅K, K.map (MulAut.conj g).toMonoidHom⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (hcomm x hx y hy).symm
  exact ⟨hK', hcomm, exists_mulEquiv_sup_prod hs hp hcomm0⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
