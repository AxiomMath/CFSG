module

public import CFSG.LocalAnalysis.AGLEmbedding.TimmesfeldRouteAux
public import CFSG.LocalAnalysis.AGLEmbedding.CaseTwoDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.AGLEmbedding

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.RankThreeCoreUniqueness.Helpers

section Center

theorem center_eq_bot_of_mulEquiv_lie {Λ : Type*} [Group Λ] (hΛ : Group.IsPerfect Λ)
    {d : TauCeti.ValidLieTypeIndex} (φ : Λ ≃* (TauCeti.CFSGIndex.lie d).Group) :
    Subgroup.center Λ = ⊥ := by
  have hQ : Group.IsPerfect (TauCeti.CFSGIndex.lie d).Group :=
    Group.IsPerfect.ofSurjective (f := φ.toMonoidHom) φ.surjective
  exact GorensteinWalter.center_eq_bot_of_mulEquiv φ (center_quotient_center_eq_bot_of_isPerfect hQ)

theorem center_eq_bot_of_mulEquiv_alternating {Λ : Type*} [Group Λ]
    (hnab : ∃ a b : Λ, a * b ≠ b * a) {n : ℕ} (φ : Λ ≃* alternatingGroup (Fin n)) :
    Subgroup.center Λ = ⊥ := by
  have h4 : 4 ≤ n := by
    by_contra! hn
    obtain ⟨a, b, hab⟩ := hnab
    refine hab (φ.injective ?_)
    rw [map_mul, map_mul]
    refine mul_comm_of_card_le_three ?_ _ _
    rcases (show n ≤ 1 ∨ 2 ≤ n by omega) with hn1 | hn2
    · rw [alternatingGroup.eq_bot_of_card_le_two (by rw [Nat.card_fin]; omega),
        Subgroup.card_bot]
      omega
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
      rw [nat_card_alternatingGroup, Nat.card_fin]
      interval_cases n <;> decide
  exact GorensteinWalter.center_eq_bot_of_mulEquiv φ (alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega))

theorem center_eq_bot_of_isOrthogonalTwo {Λ : Type} [Group Λ] (hΛ : Group.IsPerfect Λ)
    (hnab : ∃ a b : Λ, a * b ≠ b * a) (hO : IsOrthogonalTwo Λ) : Subgroup.center Λ = ⊥ := by
  rcases hO with ⟨d, -, ⟨φ⟩⟩ | ⟨n, -, ⟨φ⟩⟩
  · exact center_eq_bot_of_mulEquiv_lie hΛ φ
  · exact center_eq_bot_of_mulEquiv_alternating hnab φ

theorem IsOrthogonalTwo.of_mulEquiv {Λ Y : Type} [Group Λ] [Group Y] (e : Y ≃* Λ)
    (hO : IsOrthogonalTwo Λ) : IsOrthogonalTwo Y := by
  rcases hO with ⟨d, hd, ⟨φ⟩⟩ | ⟨n, hn, ⟨φ⟩⟩
  · exact Or.inl ⟨d, hd, ⟨e.trans φ⟩⟩
  · exact Or.inr ⟨n, hn, ⟨e.trans φ⟩⟩

end Center

section Blocks

variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M H R : Subgroup G}

theorem D1PhaseThree.false_of_nineThreeTwo (h : D1PhaseThree p P M H R) (h85 : Asc81bEightFive)
    (hD2 : D1NoXBlock) (hL28 : KFactL28Parabolic) {L : Subgroup G}
    (hL : IsWeakSBlock M (pCoreOf 2 H) L) (h2 : NineThreeTwo M (pCoreOf 2 H) L)
    (hY : IsCaseTwoGroup 3 (↥(barM M L) ⧸ Subgroup.center ↥(barM M L))) : False := by
  have hnot := (h.nineThree_not_one h85 hD2 hL).2 h2
  obtain ⟨-, ⟨hPL, T₂, hT₂, hN⟩, hS⟩ := h2
  obtain ⟨-, hK7⟩ := hL28 _ hL.component.2.2 hY
  have hJ : (barM M (Subgroup.normalizer (pCoreOf 2 H : Set G) ⊓ L)).subgroupOf (barM M L) ≠ ⊤ := by
    intro htop
    apply hL.not_le_normalizer
    intro l hl
    have h1 : (⟨QuotientGroup.mk' (CFSG.pCore 2 ↥M) ⟨l, hL.le hl⟩, ⟨⟨l, hL.le hl⟩, hl, rfl⟩⟩ :
        ↥(barM M L)) ∈ (barM M (Subgroup.normalizer (pCoreOf 2 H : Set G) ⊓ L)).subgroupOf
          (barM M L) := htop ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyl⟩ := Subgroup.mem_subgroupOf.mp h1
    have hq : ((y⁻¹ * ⟨l, hL.le hl⟩ : ↥M) : G) ∈ pCoreOf 2 M :=
      (mk_eq_one_iff_coe_mem_pCoreOf _).mp (by rw [map_mul, map_inv, hyl, inv_mul_cancel])
    have hqS := h.twoCore_M_le h.twoCore_inf hq
    have hyN : (y : G) ∈ Subgroup.normalizer (pCoreOf 2 H : Set G) :=
      (Subgroup.mem_subgroupOf.mp hy).1
    have hl' : l = (y : G) * ((y⁻¹ * ⟨l, hL.le hl⟩ : ↥M) : G) := by simp
    rw [hl']
    exact Subgroup.mul_mem _ hyN (Subgroup.le_normalizer hqS)
  have hP := hK7 _ _ (isSylowTwoOf_subgroupOf_top_of_isSylowTwoOf hT₂)
    (fun x hx => Subgroup.mem_subgroupOf.mpr (hN ⟨x.2, GorensteinWalter.normalizer_mem_of_normalizer_subgroupOf hT₂.1 hx⟩))
    hJ
  have hcore := congrArg (Subgroup.map (barM M L).subtype) hP
  rw [pCoreOf_map_subtype, Subgroup.map_subgroupOf_eq_of_le hPL,
    Subgroup.map_subgroupOf_eq_of_le hT₂.1] at hcore
  exact hnot (by rw [hS, hcore]; exact hT₂)

theorem D1PhaseThree.false_of_block_section (h : D1PhaseThree p P M H R) (h85 : Asc81bEightFive)
    (h93 : Asc81bNineThree) (hD2 : D1NoXBlock) (hL28 : KFactL28Parabolic) {L : Subgroup G}
    (hL : IsWeakSBlock M (pCoreOf 2 H) L)
    (hK : (IsClassicalTwoOrG2 (↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ∨
        IsOrthogonalTwo (↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ∨
        ∃ n : ℕ, Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃*
          alternatingGroup (Fin n))) →
      IsCaseTwoGroup 3 (↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ∧
        ¬ IsOrthogonalTwo (↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ∧
        ¬ ∃ n : ℕ, Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃*
          alternatingGroup (Fin n))) :
    False := by
  have hq := hL.component.2.2
  have hperf : Group.IsPerfect ↥(barM M L) := ⟨hq.1⟩
  have hnab : ∃ a b : ↥(barM M L), a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ :=
      CFSG.ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian _ hq
    obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center ↥(barM M L)) a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center ↥(barM M L)) b
    exact ⟨a', b', fun h' => hab (by rw [← map_mul, ← map_mul, h'])⟩
  have e₀ : Subgroup.center ↥(barM M L) = ⊥ →
      Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃* ↥(barM M L)) := fun hZ =>
    ⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot⟩
  have halt : ∀ n : ℕ, Nonempty (↥(barM M L) ≃* alternatingGroup (Fin n)) → False := by
    rintro n ⟨φ⟩
    obtain ⟨e⟩ := e₀ (center_eq_bot_of_mulEquiv_alternating hnab φ)
    have hA : ∃ n : ℕ, Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃*
        alternatingGroup (Fin n)) := ⟨n, ⟨e.trans φ⟩⟩
    exact (hK (Or.inr (Or.inr hA))).2.2 hA
  have haltq : ∀ n : ℕ, Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃*
      alternatingGroup (Fin n)) → False := fun n hn =>
    (hK (Or.inr (Or.inr ⟨n, hn⟩))).2.2 ⟨n, hn⟩
  rcases h.nineThree h93 hL with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact (h.nineThree_not_one h85 hD2 hL).1 h1
  · exact h.false_of_nineThreeTwo h85 hD2 hL28 hL h2 (hK (Or.inl h2.1)).1
  · obtain ⟨e⟩ := e₀ (center_eq_bot_of_isOrthogonalTwo hperf hnab h3.2.1)
    have hO := IsOrthogonalTwo.of_mulEquiv e h3.2.1
    exact (hK (Or.inr (Or.inl hO))).2.1 hO
  · exact haltq 6 h4.2.2.1
  · exact halt 7 h5.2.1
  · obtain ⟨-, n, hn, -⟩ := h6
    exact haltq (2 * n) hn
  · obtain ⟨-, n, hn, -⟩ := h7
    exact halt (4 * n) hn
  · obtain ⟨-, N, r, -, -, -, -, -, hN, -⟩ := h8
    exact halt N hN

end Blocks

end CFSG.AGLEmbedding
