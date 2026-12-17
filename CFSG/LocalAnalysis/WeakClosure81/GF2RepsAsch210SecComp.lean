module

public import CFSG.LocalAnalysis.WeakClosure81.EightEightDefs
import CFSG.LocalAnalysis.WeakClosure81.W183Br1Comp2

public section

namespace CFSG.LocalAnalysis.WeakClosure81.Asch210

open CFSG.Quasithin CFSG.Open Subgroup

variable {G : Type} [Group G] [Finite G]

theorem exists_four_components {Q : Type} [Group Q] [Finite Q] {H K L : Subgroup Q}
    [(K.subgroupOf H).Normal] (hL : IsComponentModN K H L) (h3 : 3 ∣ K.relIndex L)
    (t : Fin 4 → Q) (ht : ∀ i, t i ∈ H)
    (hinj : Function.Injective fun i => conjSubgroup L (t i)) :
    ∃ A : Fin 4 → Subgroup (↥H ⧸ K.subgroupOf H), (∀ i, CFSG.IsQuasisimple ↥(A i)) ∧
      (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a * b = b * a) ∧
      ∀ i, 3 ∣ Nat.card ↥(A i) := by
  classical
  let K0 : Subgroup ↥H := K.subgroupOf H
  let π : ↥H →* ↥H ⧸ K0 := QuotientGroup.mk' K0
  let Li : Fin 4 → Subgroup Q := fun i => conjSubgroup L (t i)
  let A : Fin 4 → Subgroup (↥H ⧸ K0) := fun i => ((Li i).subgroupOf H).map π
  have hker : ∀ x : ↥H, π x = 1 ↔ (x : Q) ∈ K := by
    intro x
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hHnorm : H ≤ Subgroup.normalizer (K : Set Q) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hL.2.1.trans hL.2.2.1)).mp hL.1
  have hKmap : ∀ i, K.map (MulAut.conj (t i)⁻¹).toMonoidHom = K := fun i =>
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hHnorm (H.inv_mem (ht i)))
  have hHmap : ∀ i, H.map (MulAut.conj (t i)⁻¹).toMonoidHom = H := fun i =>
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer (H.inv_mem (ht i)))
  have hLi : ∀ i, IsComponentModN K H (Li i) := fun i =>
    w183_isComponentModN_map_mulEquiv (MulAut.conj (t i)⁻¹) (hKmap i) (hHmap i) hL
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i
    exact w183_isQuasisimple_image_quotient (K := K) (H := H) (L := Li i)
      (hLi i).1 (hLi i).2.2.1 (hLi i).2.2.2.2
  · intro i j hij a ha b hb
    obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Subgroup.mem_map.mp hb
    have hne : Li i ≠ Li j := fun h => hij (hinj h)
    have hcommG : ((a' : Q) * (b' : Q) * (a' : Q)⁻¹ * (b' : Q)⁻¹) ∈ K :=
      w183_components_commute (hLi i) (hLi j) hne (a' : Q)
        (Subgroup.mem_subgroupOf.mp ha') (b' : Q) (Subgroup.mem_subgroupOf.mp hb')
    have h1 : π a' * π b' * (π a')⁻¹ * (π b')⁻¹ = 1 := by
      have h0 : π (a' * b' * a'⁻¹ * b'⁻¹) = 1 := by
        rw [hker]
        simpa using hcommG
      simpa only [map_mul, map_inv] using h0
    calc π a' * π b'
        = (π a' * π b' * (π a')⁻¹ * (π b')⁻¹) * (π b' * π a') := by group
      _ = 1 * (π b' * π a') := by rw [h1]
      _ = π b' * π a' := by group
  · intro i
    have hcard : Nat.card ↥(A i) = K.relIndex L := by
      have hcard1 : Nat.card ↥(((Li i).subgroupOf H).map π) =
          K0.relIndex ((Li i).subgroupOf H) := by
        rw [← Subgroup.relIndex_ker (K := (Li i).subgroupOf H) π, QuotientGroup.ker_mk']
      have hcard2 : K0.relIndex ((Li i).subgroupOf H) = K.relIndex (Li i) :=
        Subgroup.relIndex_subgroupOf (H := K) (K := Li i) (L := H) (hLi i).2.2.1
      have hcard3 : K.relIndex (Li i) = K.relIndex L := by
        show K.relIndex (L.map (MulAut.conj (t i)⁻¹).toMonoidHom) = K.relIndex L
        have h := Subgroup.relIndex_map_map_of_injective
          (f := (MulAut.conj (t i)⁻¹).toMonoidHom) K L (MulAut.conj (t i)⁻¹).injective
        rwa [hKmap i] at h
      exact hcard1.trans (hcard2.trans hcard3)
    rw [hcard]
    exact h3

end CFSG.LocalAnalysis.WeakClosure81.Asch210
