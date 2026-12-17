module

public import CFSG.RankThree.GroupTheory.SteinbergCETwoCoreAlpha
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.RankThree.GroupTheory.SteinbergBY

open CFSG CFSG.RankThree.GroupTheory

variable {G H : Type*} [Group G] [Group H]

theorem map_inSubgroup_pCore_of_injective (p : ℕ) (f : G →* H) (hf : Function.Injective f)
    (K : Subgroup G) :
    (inSubgroup (pCore p) K).map f = inSubgroup (pCore p) (K.map f) := by
  rw [inSubgroup, inSubgroup, ← pCore_map_iso p (K.equivMapOfInjective f hf), Subgroup.map_map,
    Subgroup.map_map]
  rfl

theorem map_inSubgroup_pCore (p : ℕ) (f : G ≃* H) (K : Subgroup G) :
    (inSubgroup (pCore p) K).map f.toMonoidHom =
      inSubgroup (pCore p) (K.map f.toMonoidHom) :=
  map_inSubgroup_pCore_of_injective p f.toMonoidHom f.injective K

theorem map_inSubgroup_pCore_centralizer (p : ℕ) (f : G ≃* H) (b : G) :
    (inSubgroup (pCore p) (Subgroup.centralizer ({b} : Set G))).map f.toMonoidHom =
      inSubgroup (pCore p) (Subgroup.centralizer ({f b} : Set H)) := by
  rw [map_inSubgroup_pCore, map_centralizer_singleton_eq]

theorem map_twoCoreX (f : G ≃* H) (B : Subgroup G) :
    (twoCoreX B).map f.toMonoidHom = twoCoreX (B.map f.toMonoidHom) := by
  ext y
  rw [Subgroup.mem_map_equiv, mem_twoCoreX_iff, mem_twoCoreX_iff]
  constructor
  · intro h b' hb' hb'1
    rw [Subgroup.mem_map_equiv] at hb'
    have hne : f.symm b' ≠ 1 := fun h1 => hb'1 (by simpa using congrArg f h1)
    have hmem := Subgroup.mem_map_of_mem f.toMonoidHom (h _ hb' hne)
    rw [map_inSubgroup_pCore_centralizer] at hmem
    simpa using hmem
  · intro h b hb hb1
    have hne : f b ≠ 1 := fun h1 => hb1 (f.injective (by simpa using h1))
    have hmem := h (f b) (Subgroup.mem_map_of_mem f.toMonoidHom hb) hne
    rw [← map_inSubgroup_pCore_centralizer, Subgroup.mem_map_equiv] at hmem
    exact hmem

theorem map_twoCoreJ (f : G ≃* H) (B : Subgroup G) :
    (twoCoreJ B).map f.toMonoidHom = twoCoreJ (B.map f.toMonoidHom) := by
  rw [twoCoreJ, twoCoreJ]
  simp only [Subgroup.map_iSup, Subgroup.map_commutator, map_inSubgroup_pCore_centralizer]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup_le fun hb1 => ?_
    have hne : f b ≠ 1 := fun h1 => hb1 (f.injective (by simpa using h1))
    exact le_iSup₂_of_le (f b) (Subgroup.mem_map_of_mem f.toMonoidHom hb)
      (le_iSup_of_le hne le_rfl)
  · refine iSup₂_le fun b' hb' => iSup_le fun hb'1 => ?_
    have hb'' : f.symm b' ∈ B := (Subgroup.mem_map_equiv).mp hb'
    have hne : f.symm b' ≠ 1 := fun h1 => hb'1 (by simpa using congrArg f h1)
    refine le_iSup₂_of_le (f.symm b') hb'' (le_iSup_of_le hne ?_)
    rw [MulEquiv.apply_symm_apply]

theorem map_twoCoreAlpha (f : G ≃* H) (B : Subgroup G) :
    (twoCoreAlpha B).map f.toMonoidHom = twoCoreAlpha (B.map f.toMonoidHom) := by
  rw [twoCoreAlpha, twoCoreAlpha, Subgroup.map_sup, map_twoCoreJ, map_twoCoreX]

theorem alpha_isomorphism_transport (f : G ≃* H) (B : Subgroup G) :
    (twoCoreX B).map f.toMonoidHom = twoCoreX (B.map f.toMonoidHom) ∧
      (twoCoreJ B).map f.toMonoidHom = twoCoreJ (B.map f.toMonoidHom) ∧
      (twoCoreAlpha B).map f.toMonoidHom = twoCoreAlpha (B.map f.toMonoidHom) ∧
      (∀ g : G, conjugate (twoCoreAlpha B) g = twoCoreAlpha (conjugate B g)) ∧
      Subgroup.normalizer (B : Set G) ≤ Subgroup.normalizer (twoCoreAlpha B : Set G) := by
  have hconj : ∀ g : G, conjugate (twoCoreAlpha B) g = twoCoreAlpha (conjugate B g) :=
    fun g => map_twoCoreAlpha (MulAut.conj g⁻¹) B
  refine ⟨map_twoCoreX f B, map_twoCoreJ f B, map_twoCoreAlpha f B, hconj, fun g hg => ?_⟩
  have hB : B.map (MulAut.conj g⁻¹).toMonoidHom = B := map_conj_eq_of_mem_normalizer' (inv_mem hg)
  have hA : (twoCoreAlpha B).map (MulAut.conj g⁻¹).toMonoidHom = twoCoreAlpha B := by
    rw [map_twoCoreAlpha, hB]
  simpa using inv_mem (mem_normalizer_of_map_conj_eq' hA)

end CFSG.RankThree.GroupTheory.SteinbergBY

end

namespace CFSG.RankThree.PartOne
open Subgroup
open CFSG
open scoped commutatorElement

public theorem eq_top_of_isSubnormal_perfect_of_quasisimple {Q : Type*} [Group Q]
    (hQ : CFSG.IsQuasisimple Q) {N : Subgroup Q} (hN : N.IsSubnormal)
    (hNp : Group.IsPerfect N) (hN1 : N ≠ ⊥) : N = ⊤ := by
  obtain ⟨hperf, hsimple, -⟩ := hQ
  have h1 : (N.map (QuotientGroup.mk' (Subgroup.center Q))).IsSubnormal :=
    hN.map (QuotientGroup.mk'_surjective _)
  rcases h1.eq_bot_or_top_of_isSimpleGroup hsimple with hbot | htop
  · exfalso
    have hle : N ≤ Subgroup.center Q := by
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    apply hN1
    have hcomm : ⁅N, N⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro n hn m hm
      exact (Subgroup.mem_center_iff.mp (hle hn) m)
    rw [← Subgroup.isPerfect_iff.mp hNp, hcomm]
  · have hsup : N ⊔ Subgroup.center Q = ⊤ := by
      have h2 := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.center Q)) N
      rw [htop, Subgroup.comap_top, QuotientGroup.ker_mk'] at h2
      exact h2.symm
    have hle : commutator Q ≤ N := by
      rw [_root_.commutator_def, Subgroup.commutator_le]
      intro x _ y _
      have hx : x ∈ N ⊔ Subgroup.center Q := hsup ▸ Subgroup.mem_top x
      have hy : y ∈ N ⊔ Subgroup.center Q := hsup ▸ Subgroup.mem_top y
      obtain ⟨n, hn, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      obtain ⟨n', hn', z', hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
      have e : ⁅n * z, n' * z'⁆ = ⁅n, n'⁆ := by
        rw [Subgroup.mem_center_iff.mp hz n, Subgroup.mem_center_iff.mp hz' n']
        exact commutatorElement_mul_central' hz hz' n n'
      rw [e, commutatorElement_def]
      exact N.mul_mem (N.mul_mem (N.mul_mem hn hn') (N.inv_mem hn)) (N.inv_mem hn')
    rw [hperf.commutator_eq_top] at hle
    exact top_le_iff.mp hle

end CFSG.RankThree.PartOne

namespace CFSG.RankThree.PartOne.Sec9B
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem normalizer_zpowers_le_normalizer_centralizer (b : G) :
    Subgroup.normalizer (Subgroup.zpowers b : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer ({b} : Set G) : Set G) := by
  intro g hg
  rw [centralizer_singleton_eq_centralizer_zpowers]
  exact mem_normalizer_centralizer_of_mem hg

end CFSG.RankThree.PartOne.Sec9B
