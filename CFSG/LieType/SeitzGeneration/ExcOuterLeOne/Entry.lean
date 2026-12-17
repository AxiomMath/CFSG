module

public import CFSG.LieType.SeitzGeneration.ExcOuterLeOne.Defs

open CFSG.RankThree.PartOne.CTP
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public section

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne



section Entry

variable {τ : Tag} {K : Type} [Field K]

abbrev rootLabel {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) : Label τ := Sum.inr ⟨γ, hγ⟩

abbrev negLabel {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) : Label τ := rootLabel (isRoot_neg_iff.2 hγ)

@[expose] noncomputable def entry (g : adjointGroup τ K) (a b : Label τ) : K :=
  (endHom K g) (Finsupp.single b 1) a

theorem entry_entrywiseAdjointAut (σ : K ≃+* K) (g : adjointGroup τ K) (a b : Label τ) :
    entry (entrywiseAdjointAut τ σ g) a b = σ (entry g a b) := by
  have h : endHom K (entrywiseAdjointAut τ σ g) = entrywise σ.toRingHom (endHom K g) := rfl
  unfold entry
  rw [h, entrywise_single]
  simp

theorem mem_subfieldGroup_iff_entry (σ : K ≃+* K) (g : adjointGroup τ K) :
    g ∈ subfieldGroup τ σ ↔ ∀ a b, σ (entry g a b) = entry g a b := by
  rw [subfieldGroup, mem_fixedSubgroup]
  constructor
  · intro h a b
    rw [← entry_entrywiseAdjointAut, h]
  · intro h
    refine Subtype.ext (Units.ext (Finsupp.lhom_ext' fun b => LinearMap.ext_ring (Finsupp.ext fun a => ?_)))
    have := h a b
    rw [← entry_entrywiseAdjointAut] at this
    exact this

end Entry

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne

end

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem f2E_cartan_eq {z : RootModule τ K}
    (hz : ∀ (β : Fin τ.rank → ℤ) (hβ : IsRoot τ β), z (rootLabel hβ) = 0) :
    z = ∑ j : Fin τ.rank, z (Sum.inl j) • hVec τ K j := by
  classical
  ext a
  rcases a with j | ⟨β, hβ⟩
  · simp [hVec, sum_apply, Finsupp.single_apply]
  · have h : z (Sum.inr ⟨β, hβ⟩) = 0 := hz β hβ
    simp [hVec, sum_apply, h]

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem f2E_fix_of_coord (op : K → Module.End K (RootModule τ K)) (A : Fin τ.rank → K)
    {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) {z : RootModule τ K}
    (hdec : z = ∑ j : Fin τ.rank, z (Sum.inl j) • hVec τ K j)
    (hop : ∀ (c : K) (j : Fin τ.rank), op c (hVec τ K j) = hVec τ K j + (A j * c) • rootVec τ K β)
    (hw0 : (op 1 z - z) (rootLabel hβ) = 0) (c : K) : op c z = z := by
  have hsum : ∀ (t : Fin τ.rank → K) (c : K), op c (∑ j, t j • hVec τ K j) =
      (∑ j, t j • hVec τ K j) + (∑ j, t j * (A j * c)) • rootVec τ K β := by
    intro t c
    simp only [map_sum, map_smul, hop, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  have hopz : ∀ c : K, op c z = z + (∑ j, z (Sum.inl j) * (A j * c)) • rootVec τ K β := by
    intro c
    have h : op c (∑ j, z (Sum.inl j) • hVec τ K j) = (∑ j, z (Sum.inl j) • hVec τ K j) +
        (∑ j, z (Sum.inl j) * (A j * c)) • rootVec τ K β := hsum (fun j => z (Sum.inl j)) c
    rw [← hdec] at h
    exact h
  have hT : ∀ c : K, (∑ j, z (Sum.inl j) * (A j * c)) = (∑ j, z (Sum.inl j) * (A j * 1)) * c := by
    intro c
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hT1 : (∑ j, z (Sum.inl j) * (A j * 1)) = 0 := by
    have h1 : op 1 z - z = (∑ j, z (Sum.inl j) * (A j * 1)) • rootVec τ K β := by
      rw [hopz 1]
      abel
    rw [h1, Blueprint.Chevalley.rootVec_eq_basisVec_of_isRoot hβ] at hw0
    simpa using hw0
  rw [hopz c, hT c, hT1, zero_mul, zero_smul, add_zero]

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne
