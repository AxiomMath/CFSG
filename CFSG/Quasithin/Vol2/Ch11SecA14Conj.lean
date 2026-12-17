module

public import CFSG.Quasithin.Vol2.Ch11StatementsA
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecA

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13

variable {G : Type} [Group G]

theorem isSubnormal_map_equiv (e : G ≃* G) {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal (H.map e.toMonoidHom) (K.map e.toMonoidHom) :=
  h.map e.toMonoidHom

theorem isCComponent_map_equiv (e : G ≃* G) {K X : Subgroup G} (h : quasithinIsCComponent K X) :
    quasithinIsCComponent (K.map e.toMonoidHom) (X.map e.toMonoidHom) := by
  obtain ⟨hK1, hKK, hKX, hmin⟩ := h
  refine ⟨?_, ?_, isSubnormal_map_equiv e hKX, ?_⟩
  · intro hb
    apply hK1
    rw [← OddStandard.Solomon75.map_symm_map_mulEquiv e K, hb, Subgroup.map_bot]
  · rw [← Subgroup.map_commutator, hKK]
  · intro K' hK' hK'1 hK'K' hsn
    have hKK : (K'.map e.symm.toMonoidHom).map e.toMonoidHom = K' := by
      have := OddStandard.Solomon75.map_symm_map_mulEquiv e.symm K'
      rwa [MulEquiv.symm_symm] at this
    have h1 : K'.map e.symm.toMonoidHom < K := by
      refine lt_of_le_of_ne ?_ fun heq => hK'.ne ?_
      · have := Subgroup.map_mono (f := e.symm.toMonoidHom) hK'.le
        rwa [OddStandard.Solomon75.map_symm_map_mulEquiv] at this
      · rw [← hKK, heq]
    refine hmin _ h1 ?_ ?_ ?_
    · intro hb
      apply hK'1
      rw [← OddStandard.Solomon75.map_symm_map_mulEquiv e.symm K', MulEquiv.symm_symm, hb, Subgroup.map_bot]
    · rw [← Subgroup.map_commutator, hK'K']
    · have := isSubnormal_map_equiv e.symm hsn
      rwa [OddStandard.Solomon75.map_symm_map_mulEquiv] at this

variable [Finite G]

theorem map_conj_perfectCore (H : Subgroup G) (g : G) :
    (perfectCore H).map (MulAut.conj g).toMonoidHom =
      perfectCore (H.map (MulAut.conj g).toMonoidHom) :=
  map_perfectCore _ H

theorem map_conj_lOf {L : Subgroup G} (U : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) :
    (LOf L U).map (MulAut.conj g).toMonoidHom = LOf L (U.map (MulAut.conj g).toMonoidHom) := by
  rw [LOf, map_conj_perfectCore]
  congr 1
  ext x
  rw [mem_conj_map, Subgroup.mem_inf, Subgroup.mem_inf, mem_normalizer_map_conj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := (Subgroup.mem_normalizer_iff.mp hg _).mp h1
    simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) _).mp h1
    simpa using this

end CFSG.Quasithin.Vol2.Ch11.SecA
