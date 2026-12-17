module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.GH74.GLS.Pattern
public import CFSG.GH74.GLS.Stage1.Thm2.Recip.Core
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.GLS.Bg.Iii2

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Assembly.LowTwoRank CFSG.GH74.GLS.Stage1.Thm2.Recip
  CFSG.ABGLocalTools

section Counting

variable {G : Type} [Group G]

@[expose] noncomputable def rrNum (x : G) : ℕ := Set.ncard {K : Subgroup G | IsRigidRankOneComp x K}

@[expose] noncomputable def cLog (x : G) : ℕ :=
  (Nat.card ↥(centralizer ({x} : Set G))).factorization 2

open scoped Classical in
@[expose] noncomputable def rrMem (x : G) : ℕ := if x ∈ rigidProduct x then 1 else 0

theorem rrMem_eq_one_iff {x : G} : rrMem x = 1 ↔ x ∈ rigidProduct x := by
  unfold rrMem
  by_cases h : x ∈ rigidProduct x <;> simp [h]

theorem rrMem_le_one (x : G) : rrMem x ≤ 1 := by
  unfold rrMem
  split_ifs <;> simp

theorem pow_le_cLog [Finite G] {y : G} {S : Subgroup G} (hS : S ≤ centralizer ({y} : Set G)) {k : ℕ}
    (hk : Nat.card ↥S = 2 ^ k) : k ≤ cLog y := by
  have hdvd : 2 ^ k ∣ Nat.card ↥(centralizer ({y} : Set G)) := hk ▸ Subgroup.card_dvd_of_le hS
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').1 hdvd

theorem exists_lex_max {α : Type*} [Finite α] {S : Set α} (hS : S.Nonempty) (f g h : α → ℕ) :
    ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a ∧ (f b = f a → g b ≤ g a ∧ (g b = g a → h b ≤ h a)) := by
  obtain ⟨a, haS, hmax⟩ := Set.exists_max_image S
    (fun a => toLex (f a, toLex (g a, h a))) S.toFinite hS
  refine ⟨a, haS, fun b hb => ?_⟩
  have hb' := hmax b hb
  simp only [Prod.Lex.toLex_le_toLex] at hb'
  omega

end Counting

section TwoGroups

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_sylow_mem {x : G} (hx : orderOf x = 2) :
    ∃ T : Subgroup G, IsSylowOf 2 T (centralizer ({x} : Set G)) ∧ x ∈ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hxC : x ∈ centralizer ({x} : Set G) := mem_centralizer_self x
  have hA : IsPGroup 2 ↥(Subgroup.zpowers (⟨x, hxC⟩ : ↥(centralizer ({x} : Set G)))) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hx]
    norm_num
  obtain ⟨Q, hQ⟩ := hA.exists_le_sylow
  exact ⟨(Q : Subgroup ↥(centralizer ({x} : Set G))).map (centralizer ({x} : Set G)).subtype,
    ⟨Q, rfl⟩, ⟨⟨x, hxC⟩, hQ (Subgroup.mem_zpowers _), rfl⟩⟩

end TwoGroups

end CFSG.GH74.GLS.Bg.Iii2
