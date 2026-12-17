module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Eight90Sz5Defs
import CFSG.LocalAnalysis.EvenBN.GMSK.SzFacts
import CFSG.CharacterTheory.TwoRankLowerBound.RankOneClassification
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Mathlib.LinearAlgebra.FiniteDimensional.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Sz5

open Subgroup

open Subgroup CFSG.Open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem sz5e1_kfo_eight {X : Type} [Group X] [Finite X] {n : ℕ} (hn : 3 ≤ n)
    (h : IsSz X n) :
    ∃ E : Subgroup X, IsMulCommutative E ∧ (∀ x ∈ E, x ^ 2 = 1) ∧ Nat.card E = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB := CFSG.LocalAnalysis.EvenBN.GMSK.fusionBenderBorel_of_lieModel_twistedB2 h
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 X))
  obtain ⟨-, -, hsq, hZ, -⟩ := hB Q
  set Z := Subgroup.center (Q : Subgroup X)
  obtain ⟨E, hE⟩ := Sylow.exists_subgroup_card_pow_prime (G := Z) 2 (n := 3)
    (by rw [hZ]; exact pow_dvd_pow 2 hn)
  set f : Z →* X := (Q : Subgroup X).subtype.comp Z.subtype
  have hf : Function.Injective f :=
    (Q : Subgroup X).subtype_injective.comp Z.subtype_injective
  refine ⟨E.map f, ⟨⟨fun a b => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.mp b.2
    apply Subtype.ext
    change (a : X) * b = b * a
    rw [← hxa, ← hyb, ← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (Subgroup.mem_center_iff.mp y.2 (x : Q))
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow]
    have : x ^ 2 = 1 := Subtype.ext (hsq x x.2)
    rw [this, map_one]
  · rw [Subgroup.card_map_of_injective hf, hE]
    norm_num

public theorem sz5e1_kfo_pair {R : Type} [Group R] [Finite R] (h : 2 ≤ twoRank R) :
    ∃ a b : R, orderOf a = 2 ∧ orderOf b = 2 ∧ a ≠ b ∧ Commute a b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E, -, ⟨hcomm, hsq⟩, hcard⟩ :=
    CFSG.SectionRank.exists_pRank (G := R) (p := 2) (by norm_num) ⊤
  have h' : 2 ≤ CFSG.Open.pRank 2 (⊤ : Subgroup R) := h
  have h4 : 4 ≤ Nat.card E := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ CFSG.Open.pRank 2 (⊤ : Subgroup R) := Nat.pow_le_pow_right (by norm_num) h'
  obtain ⟨a, haE, ha1⟩ : ∃ a ∈ E, a ≠ 1 := by
    by_contra hno
    push Not at hno
    have : E = ⊥ := eq_bot_iff.mpr fun a ha => Subgroup.mem_bot.mpr (hno a ha)
    rw [this, Subgroup.card_bot] at h4
    omega
  have hao : orderOf a = 2 := orderOf_eq_prime (hsq a haE) ha1
  obtain ⟨b, hbE, hbn⟩ : ∃ b ∈ E, b ∉ Subgroup.zpowers a := by
    by_contra hno
    push Not at hno
    have hle : E ≤ Subgroup.zpowers a := fun b hb => hno b hb
    have := Subgroup.card_le_of_le hle
    rw [Nat.card_zpowers, hao] at this
    omega
  have hb1 : b ≠ 1 := fun h1 => hbn (h1 ▸ Subgroup.one_mem _)
  refine ⟨a, b, hao, orderOf_eq_prime (hsq b hbE) hb1,
    fun hab => hbn (hab ▸ Subgroup.mem_zpowers a), ?_⟩
  exact congrArg Subtype.val (hcomm.is_comm.comm ⟨a, haE⟩ ⟨b, hbE⟩)

private theorem sz5e1_kfo_klein {K : Type} [Group K] [Finite K] (R : Subgroup K) [R.Normal]
    (hK : SzSetup K R) :
    ∃ a b : K, orderOf a = 2 ∧ orderOf b = 2 ∧ a ≠ b ∧ Commute a b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E, hEc, hEs, hE8⟩ := sz5e1_kfo_eight (X := K ⧸ R) (n := 3) (le_refl 3) hK.2.2
  set π : K →* K ⧸ R := QuotientGroup.mk' R with hπ
  set R' : Subgroup K := E.comap π with hR'
  have hRp : IsPGroup 2 R' := by
    intro g
    have hg2 : ((g : K) ^ 2) ∈ R := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact hEs _ g.2
    obtain ⟨k, hk⟩ := hK.2.1 ⟨(g : K) ^ 2, hg2⟩
    refine ⟨k + 1, Subtype.ext ?_⟩
    have := congrArg Subtype.val hk
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this
    rw [pow_succ', pow_mul]
    simpa using this
  by_contra hno
  push Not at hno
  have hrank : twoRank R' ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨a, b, ha, hb, hab, hc⟩ := sz5e1_kfo_pair (R := R') h
    exact hno (a : K) (b : K) (by rw [Subgroup.orderOf_coe]; exact ha)
      (by rw [Subgroup.orderOf_coe]; exact hb) (fun h => hab (Subtype.ext h))
      (hc.map R'.subtype)
  let f : ↥R' →* ↥E := (π.comp R'.subtype).codRestrict E (fun r => r.2)
  have hf : Function.Surjective f := by
    intro e
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective R (e : K ⧸ R)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change π x ∈ E
    rw [hπ, hx]
    exact e.2
  have hgen : ∃ x y : ↥R', ∀ r : ↥R', r ∈ Subgroup.closure ({x, y} : Set ↥R') := by
    rcases CFSG.TwoRankLowerBound.Helpers.rank_one_two_group_cyclic_or_quaternion ↥R' hRp
      hrank with hcyc | ⟨e, -, ⟨iso⟩⟩
    · exact sz5e1_kfo_two_gen_cyclic
    · exact sz5e1_kfo_two_gen_map iso.symm.toMonoidHom iso.symm.surjective (sz5e1_kfo_two_gen_quat _)
  exact sz5e1_kfo_not_two_gen (fun a b => hEc.is_comm.comm a b)
    (fun a => Subtype.ext (hEs a a.2)) hE8 (sz5e1_kfo_two_gen_map f hf hgen)

theorem sz5e1_klein_four {K : Type} [Group K] [Finite K] (R : Subgroup K) [R.Normal]
    (hK : SzSetup K R) :
    ∃ a b : K, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a := by
  obtain ⟨a, b, hao, hbo, hab, hc⟩ := sz5e1_kfo_klein R hK
  refine ⟨a, b, ?_, ?_, hab, ?_, ?_, hc.eq⟩
  · rintro rfl
    rw [orderOf_one] at hao
    omega
  · rintro rfl
    rw [orderOf_one] at hbo
    omega
  · rw [← hao]
    exact pow_orderOf_eq_one a
  · rw [← hbo]
    exact pow_orderOf_eq_one b

theorem sz5e1_klein_sum {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (hF : ringChar F ≠ 2) (a b : V ≃ₗ[F] V) (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (hab : a * b = b * a) :
    Module.finrank F V ≤ Module.finrank F (fixSpaceOf a) +
      Module.finrank F (fixSpaceOf b) + Module.finrank F (fixSpaceOf (a * b)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have ha' : a.toLinearMap * a.toLinearMap = 1 := by
    have h := congrArg (fun e : V ≃ₗ[F] V => (e : V →ₗ[F] V)) ha
    simpa [pow_two, LinearEquiv.coe_toLinearMap_mul, Module.End.one_eq_id] using h
  have hb' : b.toLinearMap * b.toLinearMap = 1 := by
    have h := congrArg (fun e : V ≃ₗ[F] V => (e : V →ₗ[F] V)) hb
    simpa [pow_two, LinearEquiv.coe_toLinearMap_mul, Module.End.one_eq_id] using h
  have hab' : a.toLinearMap * b.toLinearMap = b.toLinearMap * a.toLinearMap := by
    have h := congrArg (fun e : V ≃ₗ[F] V => (e : V →ₗ[F] V)) hab
    simpa [LinearEquiv.coe_toLinearMap_mul] using h
  have hmain := sz5e1_ksu_three_fix (F := F) (V := V) h2 a.toLinearMap b.toLinearMap ha' hb' hab'
  have e1 : fixSpaceOf a = LinearMap.ker (a.toLinearMap - 1) := by
    simp [fixSpaceOf, Module.End.one_eq_id]
  have e2 : fixSpaceOf b = LinearMap.ker (b.toLinearMap - 1) := by
    simp [fixSpaceOf, Module.End.one_eq_id]
  have e3 : fixSpaceOf (a * b) = LinearMap.ker (a.toLinearMap * b.toLinearMap - 1) := by
    simp [fixSpaceOf, LinearEquiv.coe_toLinearMap_mul, Module.End.one_eq_id]
  rw [e1, e2, e3]
  exact hmain

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Sz5
