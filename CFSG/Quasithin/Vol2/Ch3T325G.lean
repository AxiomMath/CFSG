module

public import CFSG.Quasithin.Vol2.Ch3Sec2Conj
public import CFSG.Quasithin.Background.F918P6
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.H13.T325

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique
open scoped IsMulCommutative Pointwise

section Dictionary

variable {G : Type} [Group G] {A : Subgroup G}

theorem biSup_smul_eq_of_actCompat {G₁ G₂ P : Type*} [Group G₁] [Group G₂] [CommGroup P]
    [MulDistribMulAction G₁ P] [MulDistribMulAction G₂ P] {X₁ : Subgroup G₁} {X₂ : Subgroup G₂}
    (h : ActCompat (MonoidHom.id P) X₁ X₂) (J : Subgroup P) :
    (⨆ y ∈ X₁, y • J) = ⨆ y ∈ X₂, y • J := by
  have key : ∀ (y₁ : G₁) (y₂ : G₂), (∀ p : P, y₁ • p = y₂ • p) → y₁ • J = y₂ • J := by
    intro y₁ y₂ hy
    ext x
    rw [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, (hy j).symm.trans hx⟩,
      fun ⟨j, hj, hx⟩ => ⟨j, hj, (hy j).trans hx⟩⟩
  refine le_antisymm (iSup₂_le fun y hy => ?_) (iSup₂_le fun y hy => ?_)
  · obtain ⟨a, ha, hya⟩ := h.fwd y hy
    rw [key y a hya]
    exact le_iSup₂_of_le a ha le_rfl
  · obtain ⟨b, hb, hby⟩ := h.bwd y hy
    rw [← key b y hby]
    exact le_iSup₂_of_le b hb le_rfl

end Dictionary

end CFSG.Quasithin.H13.T325
