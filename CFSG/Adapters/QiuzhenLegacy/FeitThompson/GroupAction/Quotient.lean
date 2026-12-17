module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Perm.ViaEmbedding

public section

namespace CFSG

theorem subgroup_solvable_of_solvable {G : Type*} [Group G]
    [Group.IsSolvable G] (H : Subgroup G) : Group.IsSolvable H := by
  infer_instance

end CFSG

end

namespace CFSG.StandardType

public theorem oaG_image_via {k n : ℕ} {π π' : Fin (k + 4) ≃ Fin n}
    {σ : Equiv.Perm (Fin (k + 3))}
    (hπ : π' =
      (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (k + 3) ↪ Fin (k + 4)) σ).trans π)
    (P : Finset (Fin (k + 3))) :
    (fun i => π i.castSucc) '' ((P.image σ : Finset (Fin (k + 3))) : Set (Fin (k + 3))) =
      (fun i => π' i.castSucc) '' (P : Set (Fin (k + 3))) := by
  rw [Finset.coe_image, Set.image_image]
  congr 1
  funext i
  rw [hπ]
  change π (Fin.castSucc (σ i)) =
    π ((Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (k + 3) ↪ Fin (k + 4)) σ)
      (Fin.castSucc i))
  rw [show (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (k + 3) ↪ Fin (k + 4)) σ)
      (Fin.castSucc i) = Fin.castSucc (σ i) from by
    rw [Equiv.Perm.viaEmbeddingHom_apply, ← Fin.castSuccEmb_apply i,
      Equiv.Perm.viaEmbedding_apply, Fin.castSuccEmb_apply]]

end CFSG.StandardType

namespace CFSG.Quasithin.H13.Ch4.G443J4
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.ne_bot_zpowers {z : G} (hz : z ≠ 1) : Subgroup.zpowers z ≠ ⊥ := fun h => hz (by
  have : z ∈ Subgroup.zpowers z := Subgroup.mem_zpowers z
  rwa [h, Subgroup.mem_bot] at this)

end CFSG.Quasithin.H13.Ch4.G443J4

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S5
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem commutator_eq_top_of_simple {N : Type*} [Group N] (hs : IsSimpleGroup N)
    (hab : ∃ a b : N, a * b ≠ b * a) : commutator N = ⊤ := by
  rcases hs.eq_bot_or_eq_top_of_normal (commutator N) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hab
    apply hab
    have h1 : ⁅a, b⁆ ∈ commutator N :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  · exact h

end CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S5
