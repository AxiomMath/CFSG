module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Quasithin.Background.F1Models
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.Quasithin.Fan86.Model

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits

section Basic

theorem pCoreOf_top_eq (G : Type*) [Group G] : pCoreOf 2 (⊤ : Subgroup G) = Open.pCore 2 G := by
  unfold pCoreOf
  rw [← map_pCore_mulEquiv 2 (Subgroup.topEquiv (G := G)).symm, Subgroup.map_map]
  have h : (Subgroup.subtype ⊤).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom =
      MonoidHom.id G := by
    ext x
    rfl
  rw [h, Subgroup.map_id]

variable {G : Type*} [Group G]

end Basic

section CharTwo

variable {N : Type*} [Group N] [Finite N]

theorem charTwo_of_index_le_two {X X' J : Subgroup N} (hXX' : X ≤ X')
    (hidx : X.relIndex X' ≤ 2) (hJ : IsPGroup 2 J) (hJX : J ≤ X)
    (hn : X' ≤ Subgroup.normalizer (J : Set N))
    (hC : X ⊓ Subgroup.centralizer (J : Set N) ≤ J) : CharTwo X' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hJQ : J ≤ pCoreOf 2 X' := le_pCoreOf_of_le_normalizer 2 (hJX.trans hXX') hn hJ
  set C := X' ⊓ Subgroup.centralizer (pCoreOf 2 X' : Set N) with hCdef
  have hXC : X ⊓ C ≤ J := fun x hx =>
    hC ⟨hx.1, Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hJQ) hx.2.2⟩
  have hXCp : IsPGroup 2 ↥(X ⊓ C) := hJ.to_le hXC
  obtain ⟨k, hk⟩ := hXCp.exists_card_eq
  have hCle : C ≤ X' := inf_le_left
  have hr : X.relIndex C ≤ 2 := by
    refine (Subgroup.relIndex_le_of_le_right hCle ?_).trans hidx
    exact Subgroup.index_ne_zero_of_finite
  have hr0 : X.relIndex C ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hcard := Subgroup.relIndex_mul_card (H := X) (K := C)
  rw [hk] at hcard
  have hCp : IsPGroup 2 ↥C := by
    have h12 : X.relIndex C = 1 ∨ X.relIndex C = 2 := by omega
    rcases h12 with h | h
    · exact IsPGroup.of_card (n := k) (by rw [← hcard, h, one_mul])
    · exact IsPGroup.of_card (n := k + 1) (by rw [← hcard, h, pow_succ, mul_comm])
  have hCn : X' ≤ Subgroup.normalizer (C : Set N) := by
    intro g hg
    have hgQ := le_normalizer_pCoreOf 2 X' hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨X'.mul_mem (X'.mul_mem hg hx1) (X'.inv_mem hg), centralizer_normalized hgQ hx2⟩
    · rintro ⟨hx1, hx2⟩
      have hg' : g⁻¹ ∈ Subgroup.normalizer (pCoreOf 2 X' : Set N) := Subgroup.inv_mem _ hgQ
      refine ⟨?_, ?_⟩
      · have := X'.mul_mem (X'.mul_mem (X'.inv_mem hg) hx1) hg
        simpa [mul_assoc] using this
      · have := centralizer_normalized hg' hx2
        simpa [mul_assoc] using this
  exact le_pCoreOf_of_le_normalizer 2 hCle hCn hCp

end CharTwo

section Quotient

variable (G : Type*) [Group G] [Finite G]

omit [Finite G] in
theorem card_oTwoQuot_mul : Nat.card (oTwoQuot G) * Nat.card (Open.pCore 2 G) = Nat.card G :=
  (Subgroup.card_eq_card_quotient_mul_card_subgroup (Open.pCore 2 G)).symm

end Quotient

end CFSG.Quasithin.Fan86.Model
