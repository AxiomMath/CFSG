module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import CFSG.Open.Defs
public import CFSG.Open.StatedDefs
public import CFSG.LieType.BorelTits.Basic

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits
open scoped MatrixGroups

namespace F1

instance instNormalPCoreTwo (H : Type*) [Group H] : (pCore 2 H).Normal := pCore_normal 2

end F1

abbrev oTwoQuot (H : Type*) [Group H] : Type _ := H ⧸ pCore 2 H

@[expose] def IsRankOneListed (K : Type*) [Group K] : Prop :=
  (∃ n : ℕ, 1 ≤ n ∧ Nonempty (K ≃* PSL(2, GaloisField 2 n))) ∨
  (∃ a : ℕ, Nonempty (K ≃* Sz a)) ∨
  (∃ n : ℕ, 1 ≤ n ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = (2 ^ n) ^ 2 ∧
    Nonempty (K ≃* StatedSU 3 (2 ^ n) F)) ∨
  (∃ n : ℕ, 1 ≤ n ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = (2 ^ n) ^ 2 ∧
    Nonempty (K ≃* StatedProj (StatedSU 3 (2 ^ n) F))) ∨
  Nonempty (K ≃* DihedralGroup 5)

theorem IsRankOneListed.of_mulEquiv {K K' : Type*} [Group K] [Group K'] (e : K ≃* K')
    (h : IsRankOneListed K) : IsRankOneListed K' := by
  rcases h with h | h | h | h | h
  · obtain ⟨n, hn, ⟨f⟩⟩ := h
    exact Or.inl ⟨n, hn, ⟨e.symm.trans f⟩⟩
  · obtain ⟨a, ⟨f⟩⟩ := h
    exact Or.inr (Or.inl ⟨a, ⟨e.symm.trans f⟩⟩)
  · obtain ⟨n, hn, F, i1, i2, hF, ⟨f⟩⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨n, hn, F, i1, i2, hF, ⟨e.symm.trans f⟩⟩))
  · obtain ⟨n, hn, F, i1, i2, hF, ⟨f⟩⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, F, i1, i2, hF, ⟨e.symm.trans f⟩⟩)))
  · obtain ⟨f⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans f⟩)))

end CFSG.Quasithin

end

namespace CFSG.Quasithin.ModB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_quot_of_surj_ker {K : Subgroup G} {H : Type} [Group H] {α : ↥K →* H}
    (hα : Function.Surjective α) (hker : α.ker = CFSG.pCore 2 ↥K) :
    Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) = Nat.card H :=
  Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective α hα)).toEquiv

end CFSG.Quasithin.ModB

namespace CFSG.Quasithin.H13
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_eq_card_oTwoQuot_mul_card_pCoreOf (X : Subgroup G) :
    Nat.card ↥X = Nat.card (oTwoQuot ↥X) * Nat.card ↥(pCoreOf 2 X) := by
  have h : Nat.card ↥(pCoreOf 2 X) = Nat.card ↥(CFSG.Open.pCore 2 ↥X) :=
    Subgroup.card_map_of_injective X.subtype_injective
  rw [h]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup _

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.Obs3324
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.S153D.nonempty_quot_mulEquiv_of_surjective {L : Subgroup G} {H : Type} [Group H] (α : ↥L →* H)
    (hα : Function.Surjective α) (hker : α.ker = CFSG.pCore 2 ↥L) :
    Nonempty ((↥L ⧸ CFSG.pCore 2 ↥L) ≃* H) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective α hα)⟩

end CFSG.Quasithin.H13.Obs3324

namespace CFSG.Quasithin.H13.NF314pt
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem yo2_mk_one_iff {H₀ : Subgroup G} (x : ↥H₀) :
    QuotientGroup.mk' (CFSG.pCore 2 ↥H₀) x = 1 ↔ (x : G) ∈ pCoreOf 2 H₀ := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · intro h
    exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rw [← this]
    exact hy

end CFSG.Quasithin.H13.NF314pt

namespace CFSG.Quasithin.H13.S126L26
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.He16.mk_eq_one_iff_mem_pCoreOf' {H : Subgroup G} (y : ↥H) :
    (y : ↥H ⧸ CFSG.pCore 2 ↥H) = 1 ↔ (y : G) ∈ pCoreOf 2 H :=
  (QuotientGroup.eq_one_iff y).trans (szN4_mem_pCore_iff y)

end CFSG.Quasithin.H13.S126L26

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem uc22r3e5c_bar2_map_range {X L : Subgroup G} (hLX : L ≤ X) :
    ((QuotientGroup.mk' (CFSG.pCore 2 ↥X)).comp (Subgroup.inclusion hLX)).range =
      (L.subgroupOf X).map (QuotientGroup.mk' (CFSG.pCore 2 ↥X)) := by
  ext z
  constructor
  · rintro ⟨l, rfl⟩
    exact Subgroup.mem_map.mpr ⟨⟨l, hLX l.2⟩, l.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.Quasithin.Fan86.Model
open CFSG.LieType.BorelTits
variable (G : Type*) [Group G] [Finite G]

public theorem pCore_quotient_pCore_eq_bot : Open.pCore 2 (G ⧸ Open.pCore 2 G) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q : Subgroup G := Open.pCore 2 G
  have : Q.Normal := CFSG.LieType.BorelTits.pCore_normal 2
  set π : G →* G ⧸ Q := QuotientGroup.mk' Q with hπ
  set R : Subgroup (G ⧸ Q) := Open.pCore 2 (G ⧸ Q) with hR
  have hRn : R.Normal := CFSG.LieType.BorelTits.pCore_normal 2
  have hR'n : (R.comap π).Normal := hRn.comap π
  have hR'p : IsPGroup 2 ↥(R.comap π) := by
    rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := (CFSG.LieType.BorelTits.pCore_isPGroup (G := G ⧸ Q) 2) ⟨π x, hx⟩
    have hxm : π (x ^ 2 ^ m) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val hm
    have hxQ : x ^ 2 ^ m ∈ Q := (QuotientGroup.eq_one_iff _).1 hxm
    obtain ⟨n, hn⟩ := (CFSG.LieType.BorelTits.pCore_isPGroup (G := G) 2) ⟨x ^ 2 ^ m, hxQ⟩
    refine ⟨m + n, Subtype.ext ?_⟩
    have hn' : (x ^ 2 ^ m) ^ 2 ^ n = 1 := congrArg Subtype.val hn
    change x ^ 2 ^ (m + n) = 1
    rw [pow_add, pow_mul]
    exact hn'
  have hle : R.comap π ≤ Q := CFSG.LieType.BorelTits.le_pCore 2 hR'n hR'p
  rw [Subgroup.eq_bot_iff_forall]
  intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have hx : x ∈ Q := hle hy
  exact (QuotientGroup.eq_one_iff x).2 hx

end CFSG.Quasithin.Fan86.Model
