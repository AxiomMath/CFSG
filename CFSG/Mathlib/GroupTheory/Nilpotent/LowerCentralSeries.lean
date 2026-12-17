module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Prime
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
import Mathlib.GroupTheory.IndexNormal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Nilpotent.LowerCentralSeries`

Lemmas about notions from `Mathlib.GroupTheory.Nilpotent.LowerCentralSeries` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_dvd_factorial_index_of_isSimpleGroup {K : Type*} [Group K] [Finite K]
    (hs : IsSimpleGroup K) {M : Subgroup K} (hM : M ≠ ⊤) :
    Nat.card K ∣ M.index.factorial := by
  have hcore : M.normalCore = ⊥ := by
    rcases hs.eq_bot_or_eq_top_of_normal M.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ M.normalCore_le)) hM
  have h := M.index_normalCore_dvd_factorial_index
  rwa [hcore, Subgroup.index_bot] at h

theorem card_le_factorial_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {H : Subgroup G} (hH : H ≠ ⊤) : Nat.card G ≤ H.index.factorial := by
  have hcore : H.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  have h := H.index_normalCore_le_factorial_index
  rwa [hcore, Subgroup.index_bot] at h

theorem card_le_factorial_index_of_simple {A : Type*} [Group A] [Finite A] [IsSimpleGroup A]
    (K : Subgroup A) (hK : K ≠ ⊤) : Nat.card A ≤ (K.index).factorial := by
  have h : K.normalCore.index ≤ K.index.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_le_card_group _
  have hnc : K.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ K.normalCore_le)) hK
  rwa [hnc, Subgroup.index_bot] at h

theorem card_le_factorial_of_index {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    {M : Subgroup X} (hM : M ≠ ⊤) : Nat.card X ≤ M.index.factorial := by
  have hfi : M.FiniteIndex := inferInstance
  have h1 := M.index_normalCore_le_factorial_index
  rcases (M.normalCore_normal).eq_bot_or_eq_top with h | h
  · rwa [h, Subgroup.index_bot] at h1
  · exact absurd (eq_top_iff.2 (h ▸ M.normalCore_le)) hM

open scoped commutatorElement in
open Subgroup in
theorem card_quotient_center_eq {J : Type*} [Group J] (hs : IsSimpleGroup J)
    (hn : ∃ a b : J, a * b ≠ b * a) : Nat.card (J ⧸ center J) = Nat.card J := by
  have hc : center J = ⊥ := by
    rcases (inferInstance : (center J).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hn
      exact hab (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a)
  exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hc).trans
    QuotientGroup.quotientBot).toEquiv

theorem center_eq_bot_of_simple_card {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (h2 : 2 ∣ Nat.card S) (hne : Nat.card S ≠ 2) : Subgroup.center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact h
  · exfalso
    have hcomm : ∀ a b : S, a * b = b * a := fun a b => by
      have hb : b ∈ Subgroup.center S := by
        rw [h]
        exact Subgroup.mem_top b
      exact Subgroup.mem_center_iff.1 hb a
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hnorm : (Subgroup.zpowers x).Normal :=
      ⟨fun n hn g => by
        rw [hcomm g n, mul_inv_cancel_right]
        exact hn⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) with h1 | h1
    · have hx1 : x = 1 := by
        have hmem : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
        rw [h1, Subgroup.mem_bot] at hmem
        exact hmem
      rw [hx1, orderOf_one] at hx
      norm_num at hx
    · have hc := Nat.card_zpowers x
      rw [h1, Subgroup.card_top, hx] at hc
      exact hne hc

theorem derivedSeries_perm_three_eq_bot {α : Type*} [Fintype α] [DecidableEq α]
    (h : Nat.card α = 4) : Subgroup.derivedSeries (Equiv.Perm α) 3 = ⊥ := by
  have h1 : Subgroup.derivedSeries (Equiv.Perm α) 1 ≤ alternatingGroup α :=
    Group.Abelianization.commutator_le_ker (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ)
  have hA : ⁅alternatingGroup α, alternatingGroup α⁆ =
      (alternatingGroup.kleinFour α).map (alternatingGroup α).subtype := by
    rw [alternatingGroup.kleinFour_eq_commutator h, _root_.commutator_def,
      Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h2 : Subgroup.derivedSeries (Equiv.Perm α) 2 ≤
      (alternatingGroup.kleinFour α).map (alternatingGroup α).subtype := by
    rw [Subgroup.derivedSeries_succ, ← hA]
    exact Subgroup.commutator_mono h1 h1
  rw [Subgroup.derivedSeries_succ, eq_bot_iff]
  refine (Subgroup.commutator_mono h2 h2).trans (Subgroup.commutator_le.2 ?_)
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, ← map_mul, ← map_mul]
  exact congrArg _ (congrArg Subtype.val (mul_comm_of_exponent_two
    (alternatingGroup.exponent_kleinFour_of_card_eq_four h) ⟨v, hv⟩ ⟨w, hw⟩))

theorem eq_top_of_not_dvd_factorial_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (h : ¬ Nat.card G ∣ H.index.factorial) : H = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h0 | h0
  · exfalso
    apply h
    have := H.index_normalCore_dvd_factorial_index
    rwa [h0, Subgroup.index_bot] at this
  · exact top_le_iff.mp (h0 ▸ H.normalCore_le)

theorem exists_mul_ne_of_card_sixty {S : Type*} [Group S] [IsSimpleGroup S]
    (h : Nat.card S = 60) : ∃ a b : S, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  let _ : CommGroup S := { ‹Group S› with mul_comm := fun a b => hcon a b }
  have := IsSimpleGroup.prime_card (α := S)
  rw [h] at this
  norm_num at this

theorem exists_ne_comm_of_simple {E : Type*} [Group E] [Finite E] [IsSimpleGroup E]
    (h4 : 4 ∣ Nat.card E) : ∃ a b : E, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := E) 2 ((by norm_num : 2 ∣ 4).trans h4)
  have hn : (Subgroup.zpowers g).Normal :=
    ⟨fun n hn x => by rw [hcon x n, mul_inv_cancel_right]; exact hn⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers g) with h | h
  · have hg1 : g = 1 := by
      have := Subgroup.mem_zpowers g
      rwa [h, Subgroup.mem_bot] at this
    rw [hg1, orderOf_one] at hg
    norm_num at hg
  · have hc : Nat.card E = 2 := by
      rw [← hg, ← Nat.card_zpowers, h, Subgroup.card_top]
    rw [hc] at h4
    norm_num at h4

theorem exists_noncomm_of_four_dvd {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    (h4 : 4 ∣ Nat.card X) : ∃ x y : X, x * y ≠ y * x := by
  by_contra hcon
  push Not at hcon
  let _ : CommGroup X := { (inferInstance : Group X) with mul_comm := hcon }
  have hprime := IsSimpleGroup.prime_card (α := X)
  rcases hprime.eq_one_or_self_of_dvd 4 h4 with h | h
  · omega
  · rw [← h] at hprime
    exact absurd hprime (by norm_num)

theorem exists_noncomm_of_simple {L : Type*} [Group L] [IsSimpleGroup L]
    (h4 : 4 ∣ Nat.card L) : ∃ a b : L, a * b ≠ b * a := by
  by_contra h
  have hcomm : ∀ a b : L, a * b = b * a := fun a b => not_not.mp fun hab => h ⟨a, b, hab⟩
  let _ : CommGroup L := { (inferInstance : Group L) with mul_comm := hcomm }
  have hp : (Nat.card L).Prime := IsSimpleGroup.prime_card
  rcases hp.eq_one_or_self_of_dvd 4 h4 with h1 | h1
  · norm_num at h1
  · rw [← h1] at hp
    norm_num at hp

theorem index_eq_one_of_simple {D : Type*} [Group D] [Finite D] [IsSimpleGroup D]
    (H : Subgroup D) (h : (H.index).factorial < Nat.card D) : H.index = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with hb | ht
  · exfalso
    have hdvd := H.index_normalCore_dvd_factorial_index
    rw [hb, Subgroup.index_bot] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) (not_le.mpr h)
  · have : H = ⊤ := eq_top_iff.mpr (ht ▸ H.normalCore_le)
    rw [this, Subgroup.index_top]

theorem index_ne_three_of_isSimpleGroup {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : 6 < Nat.card G) (H : Subgroup G) : H.index ≠ 3 := by
  intro h3
  have : H.FiniteIndex := ⟨by omega⟩
  have hdvd : H.normalCore.index ∣ H.index.factorial := H.index_normalCore_dvd_factorial_index
  have h6 : Nat.factorial 3 = 6 := rfl
  rw [h3, h6] at hdvd
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
  · rw [h, Subgroup.index_bot] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hH : H = ⊤ := top_le_iff.1 (h ▸ H.normalCore_le)
    rw [hH, Subgroup.index_top] at h3
    omega

theorem index_ne_two_of_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (H : Subgroup G) : H.index ≠ 2 := by
  intro h
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two h
  rcases hnorm.eq_bot_or_eq_top with hb | ht
  · rw [hb, Subgroup.index_bot] at h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card h
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (IsCyclic.commGroup.mul_comm a b)
  · rw [ht, Subgroup.index_top] at h
    exact absurd h (by norm_num)

theorem isSolvable_of_card_le_two {A : Type*} [Group A] [Finite A]
    (h : Nat.card A ≤ 2) : Group.IsSolvable A := by
  have h0 : 0 < Nat.card A := Nat.card_pos
  obtain h1 | h2 : Nat.card A = 1 ∨ Nat.card A = 2 := by omega
  · have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp h1).1
    infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic A := isCyclic_of_prime_card h2
    exact Group.isSolvable_of_comm fun a b => (IsCyclic.isMulCommutative.is_comm).comm a b

theorem isSolvable_of_card_two {G : Type*} [Group G] (h : Nat.card G = 2) :
    Group.IsSolvable G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic G := isCyclic_of_prime_card h
  let _ := IsCyclic.commGroup (α := G)
  exact Group.isSolvable_of_comm (fun a b => mul_comm a b)

theorem ker_facts_of_injective {Y Q Z : Type*} [Group Y] [Group Q] [Group Z]
    (f : Y →* Q) (g : Y →* Z) (hg : Function.Injective g) (N : Subgroup Z)
    (hfg : ∀ y, f y = 1 → g y ∈ N) (hNs : Group.IsSolvable N) (hN3 : ¬ 3 ∣ Nat.card N) :
    Group.IsSolvable f.ker ∧ ¬ 3 ∣ Nat.card f.ker := by
  let φ : f.ker →* N := (g.comp f.ker.subtype).codRestrict N fun y => hfg y y.2
  have hφ : Function.Injective φ := fun a b hab => Subtype.ext (hg (congrArg Subtype.val hab))
  refine ⟨?_, fun h3 => hN3 (h3.trans (Subgroup.card_dvd_of_injective φ hφ))⟩
  have := hNs
  exact Group.isSolvable_of_isSolvable_injective hφ

theorem mem_of_mem_normalizer_of_index_eight {Γ : Type*} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    (hΓ : Nat.card Γ = 20160) {H : Subgroup Γ} (hH : Nat.card H = 2520) {γ : Γ}
    (hγ : γ ∈ Subgroup.normalizer (H : Set Γ)) : γ ∈ H := by
  set N := Subgroup.normalizer (H : Set Γ)
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hNi := N.card_mul_index
  obtain ⟨r, hr⟩ := Subgroup.card_dvd_of_le hHN
  rw [hH] at hr
  rw [hΓ, hr] at hNi
  have hk : N.index * r = 8 := by nlinarith
  obtain ⟨m, hm, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (⟨r, hk.symm⟩ : N.index ∣ 2 ^ 3)
  have hsmall : N ≠ ⊤ → N.index ≤ 4 → False := fun hne h4 => by
    have : N.normalCore.Normal := N.normalCore_normal
    have hcore : N.normalCore = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N.normalCore with h | h
      · exact h
      · exact absurd (eq_top_iff.mpr (h ▸ N.normalCore_le)) hne
    have h1 := N.index_normalCore_dvd_factorial_index
    rw [hcore, Subgroup.index_bot, hΓ] at h1
    have h2 : N.index.factorial ≤ 24 := (Nat.factorial_le h4).trans (by decide)
    exact absurd (Nat.le_of_dvd (Nat.factorial_pos _) h1) (by omega)
  interval_cases m
  · exfalso
    have hnorm : H.Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hi)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h | h
    · rw [h, Subgroup.card_bot] at hH
      omega
    · rw [h, Subgroup.card_top, hΓ] at hH
      omega
  · exact (hsmall (fun h => by rw [h, Subgroup.index_top] at hi; omega) (by omega)).elim
  · exact (hsmall (fun h => by rw [h, Subgroup.index_top] at hi; omega) (by omega)).elim
  · have hr1 : r = 1 := by
      rw [hi] at hk
      omega
    have hcard : Nat.card N ≤ Nat.card H := by rw [hr, hr1, hH]
    rw [Subgroup.eq_of_le_of_card_ge hHN hcard]
    exact hγ

theorem mulAut_solvable_of_card_le_four (V : Type) [Group V] [Finite V] (h : Nat.card V ≤ 4) :
    Group.IsSolvable (MulAut V) := by
  have := Equiv.Perm.isSolvable h
  exact Group.isSolvable_of_isSolvable_injective (f := MulAut.toPerm V) (fun a b hab =>
    MulEquiv.ext fun x => congrArg (fun σ : Equiv.Perm V => σ x) hab)

open Subgroup in
theorem not_exists_normal_index_two {G : Type*} [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : ¬ ∃ N : Subgroup G, N.Normal ∧ N.index = 2 := by
  rintro ⟨N, hN, hidx⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with rfl | rfl
  · rw [index_bot] at hidx
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card hidx
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (IsCyclic.isMulCommutative.is_comm.comm a b)
  · rw [index_top] at hidx
    exact absurd hidx (by decide)

theorem not_isMulCommutative_of_simple {G : Type} [Group G] (hs : IsSimpleGroup G)
    (h9 : 9 ∣ Nat.card G) : ¬ IsMulCommutative G := by
  intro hc
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hc.is_comm.comm }
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rcases hp.eq_one_or_self_of_dvd 9 h9 with h | h
  · norm_num at h
  · rw [← h] at hp
    norm_num at hp

theorem simple168_no_index_three {D : Type*} [Group D] [Finite D] [IsSimpleGroup D]
    (hcard : Nat.card D = 168) (S : Subgroup D) (hS : S.index = 3) : False := by
  have hfin : S.FiniteIndex := ⟨by omega⟩
  have hnorm : S.normalCore.Normal := inferInstance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S.normalCore with h | h
  · have hdvd := S.index_normalCore_dvd_factorial_index
    rw [h, Subgroup.index_bot, hcard, hS] at hdvd
    norm_num [Nat.factorial] at hdvd
  · have : S = ⊤ := by
      rw [eq_top_iff, ← h]
      exact S.normalCore_le
    rw [this, Subgroup.index_top] at hS
    omega

theorem simple_card_dvd_factorial_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card G ∣ H.index.factorial := by
  have hcore : H.normalCore = ⊥ := by
    have := H.normalCore_normal
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (eq_top_iff.mpr (h ▸ H.normalCore_le)) hH
  have := H.index_normalCore_dvd_factorial_index
  rwa [hcore, Subgroup.index_bot] at this

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem no_normal_index_two (hs : IsSimpleGroup G) (hnab : ∃ a b : G, a * b ≠ b * a) :
    ∀ M : Subgroup G, M.Normal → M.index ≠ 2 := by
  intro M hM hidx
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M with rfl | rfl
  · have hcard : Nat.card G = 2 := by simpa [Subgroup.index_bot] using hidx
    obtain ⟨a, b, hab⟩ := hnab
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card hcard
    exact hab ((IsCyclic.commGroup (α := G)).mul_comm a b)
  · simp at hidx

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem no_index_two_of_simple (hs : IsSimpleGroup G) (hnab : ∃ a b : G, a * b ≠ b * a) :
    ∀ N : Subgroup G, N.Normal → N.index ≠ 2 := by
  intro N hN hidx
  have : N.Normal := hN
  rcases hs.eq_bot_or_eq_top_of_normal N with h | h
  · rw [h, Subgroup.index_bot] at hidx
    have : Fact (Nat.Prime (Nat.card G)) := ⟨by rw [hidx]; exact Nat.prime_two⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card rfl
    obtain ⟨a, b, hab⟩ := hnab
    exact hab (mul_comm a b)
  · rw [h, Subgroup.index_top] at hidx
    omega

end

section

variable {G : Type} [Group G] [Finite G]

theorem card_centralizer_lt [IsSimpleGroup G] (hnab : ∃ a b : G, a * b ≠ b * a)
    {x : G} (hx1 : x ≠ 1) : Nat.card ↥(Subgroup.centralizer ({x} : Set G)) < Nat.card G := by
  have hne : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
    intro htop
    have hxZ : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top g)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
    · rw [h, Subgroup.mem_bot] at hxZ
      exact hx1 hxZ
    · obtain ⟨a, b, hab⟩ := hnab
      exact hab (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)
  have h := Subgroup.card_mul_index (Subgroup.centralizer ({x} : Set G))
  have hidx : (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := fun h1 =>
    hne (Subgroup.index_eq_one.mp h1)
  have hpos : 0 < Nat.card (Subgroup.centralizer ({x} : Set G)) := Nat.card_pos
  have hidx0 : (Subgroup.centralizer ({x} : Set G)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have : 2 ≤ (Subgroup.centralizer ({x} : Set G)).index := by omega
  nlinarith

end

section

variable {Γ : Type} [Group Γ]

theorem center_eq_bot_of_card_simple (hs : IsSimpleGroup Γ) {N : ℕ} (hN : Nat.card Γ = N)
    (h2 : 2 ∣ N) (h3 : 2 < N) : Subgroup.center Γ = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Γ) with h | h
  · exact h
  · exfalso
    have : IsMulCommutative Γ := Subgroup.center_eq_top_iff.mp h
    have hp : (Nat.card Γ).Prime := Group.is_simple_iff_prime_card.mp hs
    rw [hN] at hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    omega

end

section

theorem center_eq_bot_of_isSimpleGroup {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    (h3 : 3 ∣ Nat.card X) (hne : Nat.card X ≠ 3) : Subgroup.center X = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
  · exact h
  · exfalso
    have hcomm : ∀ a b : X, a * b = b * a := fun a b => by
      have ha : a ∈ Subgroup.center X := by rw [h]; exact Subgroup.mem_top a
      exact ((Subgroup.mem_center_iff.mp ha) b).symm
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := X) 3 h3
    have hnorm : (Subgroup.zpowers x).Normal :=
      ⟨fun a _ g => by rwa [hcomm g a, mul_inv_cancel_right]⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) with h' | h'
    · rw [Subgroup.zpowers_eq_bot] at h'
      rw [h', orderOf_one] at hx
      omega
    · apply hne
      rw [← hx, ← Nat.card_zpowers, h', Subgroup.card_top]

theorem exists_mul_ne_of_simple {X : Type*} [Group X] [Finite X] [IsSimpleGroup X]
    (h2 : 2 ∣ Nat.card X) (h3 : 3 ∣ Nat.card X) : ∃ a b : X, a * b ≠ b * a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hn : (Subgroup.zpowers x).Normal :=
    ⟨fun a ha g => by rw [hc g a, mul_inv_cancel_right]; exact ha⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) with hb | ht
  · rw [Subgroup.zpowers_eq_bot] at hb
    rw [hb, orderOf_one] at hx
    norm_num at hx
  · have hcard : Nat.card X = 2 := by
      rw [← Subgroup.card_top (G := X), ← ht, Nat.card_zpowers, hx]
    have := orderOf_dvd_natCard y
    rw [hy, hcard] at this
    norm_num at this

theorem exists_noncomm_of_simple_of_four_dvd {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (h : 2 ^ 2 ∣ Nat.card G) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative G := ⟨⟨fun a b => hcon a b⟩⟩
  have hprime : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  have hpd : 2 ∣ Nat.card G := (dvd_pow_self 2 (by norm_num)).trans h
  rcases (Nat.dvd_prime hprime).1 hpd with h1 | h1
  · exact one_lt_two.ne' h1
  · rw [← h1] at h
    have h2 := Nat.le_of_dvd (by norm_num : 0 < 2) h
    omega

theorem isSolvable_of_card_two_pow {V : Type} [Group V] [Finite V] {n : ℕ}
    (h : Nat.card V = 2 ^ n) : Group.IsSolvable V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := (IsPGroup.of_card h).isNilpotent
  infer_instance

theorem six_le_index_of_card_eq_360 {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 360) {H : Subgroup G} (hH : H ≠ ⊤) : 6 ≤ H.index := by
  have hcore : H.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore]
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_perm, ← Subgroup.index_eq_card, hG] at h1
  by_contra hlt
  have h5 : H.index.factorial ≤ (5 : ℕ).factorial := Nat.factorial_le (by omega)
  have h120 : (5 : ℕ).factorial = 120 := by decide
  omega

theorem solvable_of_card_le_four {A : Type*} [Group A] [Finite A] (h : Nat.card A ≤ 4) :
    Group.IsSolvable A := by
  have hpos : 0 < Nat.card A := Nat.card_pos
  have key : ∃ p n : ℕ, p.Prime ∧ Nat.card A = p ^ n := by
    obtain h1 | h2 | h3 | h4 : Nat.card A = 1 ∨ Nat.card A = 2 ∨ Nat.card A = 3 ∨ Nat.card A = 4 :=
      by omega
    · exact ⟨2, 0, Nat.prime_two, by simpa using h1⟩
    · exact ⟨2, 1, Nat.prime_two, by simpa using h2⟩
    · exact ⟨3, 1, Nat.prime_three, by simpa using h3⟩
    · exact ⟨2, 2, Nat.prime_two, by simpa using h4⟩
  obtain ⟨p, n, hp, hn⟩ := key
  have : Fact p.Prime := ⟨hp⟩
  have := (IsPGroup.of_card hn).isNilpotent
  infer_instance

theorem sw_isSolvable_of_card_six {H : Type*} [Group H] (h : Nat.card H = 6) :
    Group.IsSolvable H := by
  have hfin : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [h]; norm_num : 3 ∣ Nat.card H)
  set P := Subgroup.zpowers x with hP
  have hPc : Nat.card ↥P = 3 := by rw [hP, Nat.card_zpowers, hx]
  have hidx : P.index = 2 := by
    have := P.card_mul_index
    rw [hPc, h] at this
    omega
  have hPn : P.Normal := Subgroup.normal_of_index_eq_two hidx
  have hPcyc : IsCyclic ↥P := isCyclic_of_prime_card hPc
  have hQc : Nat.card (H ⧸ P) = 2 := by rw [← Subgroup.index_eq_card]; exact hidx
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQcyc : IsCyclic (H ⧸ P) := isCyclic_of_prime_card hQc
  exact Group.isSolvable_of_subgroup_quotient P

section

open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

theorem normal_subgroupOf_of_isSimpleGroup_of_factorial_lt {D M : Subgroup G} (hDM : D ≤ M)
    (hD : IsSimpleGroup ↥D) {k : ℕ} (hidx : (D.subgroupOf M).index = k)
    (hcard : k.factorial < Nat.card M) : (D.subgroupOf M).Normal := by
  set D' := D.subgroupOf M with hD'
  have := hD
  have : IsSimpleGroup ↥D' := (Subgroup.subgroupOfEquivOfLe hDM).isSimpleGroup
  have hdvd := Subgroup.index_normalCore_dvd_factorial_index D'
  rw [hidx] at hdvd
  set N := D'.normalCore
  have hNle : N ≤ D' := Subgroup.normalCore_le D'
  have hN : N ≠ ⊥ := by
    intro h
    rw [h, Subgroup.index_bot] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.factorial_pos k) hdvd) (by omega)
  have hNn : (N.subgroupOf D').Normal := (Subgroup.normalCore_normal D').subgroupOf D'
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf D') with h | h
  · exfalso
    apply hN
    rw [Subgroup.subgroupOf_eq_bot] at h
    exact h.eq_bot_of_le hNle
  · rw [Subgroup.subgroupOf_eq_top] at h
    have : N = D' := le_antisymm hNle h
    rw [← this]
    exact Subgroup.normalCore_normal D'

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

/-- `⁅S_m, S_m⁆ ⊆ S_{m+m+1}` for the lower central series.  Verbatim local copy of the
(private) `lowerCentralSeries_commutator_le` of `FeitThompson/Gorenstein/Chapter8_2.lean`
(proved there from the Three Subgroups Lemma). -/
theorem lowerCentralSeries_commutator_le
    (i j : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero =>
      simp [Subgroup.lowerCentralSeries]
  | succ j ih =>
      let N : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries (i + j + 2)
      let q : G →* G ⧸ N := QuotientGroup.mk' N
      have h1le :
          ⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G).lowerCentralSeries i⁆,
            (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤ N := by
        dsimp [N]
        rw [Subgroup.commutator_comm (⊤ : Subgroup G)]
        change
          ⁅(⊤ : Subgroup G).lowerCentralSeries (i + 1),
            (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
              (⊤ : Subgroup G).lowerCentralSeries (i + j + 2)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (ih (i + 1))
      have h2le :
          ⁅⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆,
            (⊤ : Subgroup G)⁆ ≤ N := by
        dsimp [N]
        exact Subgroup.commutator_mono (ih i) le_rfl
      have h1bot :
          ⁅⁅(⊤ : Subgroup G).map q, ((⊤ : Subgroup G).lowerCentralSeries i).map q⁆,
            ((⊤ : Subgroup G).lowerCentralSeries j).map q⁆ = ⊥ := by
        apply le_bot_iff.mp
        calc
          ⁅⁅(⊤ : Subgroup G).map q, ((⊤ : Subgroup G).lowerCentralSeries i).map q⁆,
              ((⊤ : Subgroup G).lowerCentralSeries j).map q⁆ =
              (⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G).lowerCentralSeries i⁆,
                (⊤ : Subgroup G).lowerCentralSeries j⁆).map q := by
                rw [Subgroup.map_commutator, Subgroup.map_commutator]
          _ ≤ N.map q := Subgroup.map_mono h1le
          _ = ⊥ := QuotientGroup.map_mk'_self (N := N)
      have h2bot :
          ⁅⁅((⊤ : Subgroup G).lowerCentralSeries i).map q,
            ((⊤ : Subgroup G).lowerCentralSeries j).map q⁆,
            (⊤ : Subgroup G).map q⁆ = ⊥ := by
        apply le_bot_iff.mp
        calc
          ⁅⁅((⊤ : Subgroup G).lowerCentralSeries i).map q,
              ((⊤ : Subgroup G).lowerCentralSeries j).map q⁆,
              (⊤ : Subgroup G).map q⁆ =
              (⁅⁅(⊤ : Subgroup G).lowerCentralSeries i,
                (⊤ : Subgroup G).lowerCentralSeries j⁆, (⊤ : Subgroup G)⁆).map q := by
                rw [Subgroup.map_commutator, Subgroup.map_commutator]
          _ ≤ N.map q := Subgroup.map_mono h2le
          _ = ⊥ := QuotientGroup.map_mk'_self (N := N)
      have hbotq :
          ⁅⁅((⊤ : Subgroup G).lowerCentralSeries j).map q, (⊤ : Subgroup G).map q⁆,
            ((⊤ : Subgroup G).lowerCentralSeries i).map q⁆ = ⊥ := by
        exact Subgroup.commutator_commutator_eq_bot_of_rotate h1bot h2bot
      have hleq :
          (⁅⁅(⊤ : Subgroup G).lowerCentralSeries j, (⊤ : Subgroup G)⁆,
            (⊤ : Subgroup G).lowerCentralSeries i⁆).map q = ⊥ := by
        simpa [Subgroup.map_commutator] using hbotq
      have hle :
          ⁅⁅(⊤ : Subgroup G).lowerCentralSeries j, (⊤ : Subgroup G)⁆,
            (⊤ : Subgroup G).lowerCentralSeries i⁆ ≤ N := by
        have hker :=
          (Subgroup.map_eq_bot_iff
            (f := q)
            (H := ⁅⁅(⊤ : Subgroup G).lowerCentralSeries j, (⊤ : Subgroup G)⁆,
              (⊤ : Subgroup G).lowerCentralSeries i⁆)).1 hleq
        simpa [q, QuotientGroup.ker_mk'] using hker
      dsimp [N] at hle
      change ⁅(⊤ : Subgroup G).lowerCentralSeries i,
        ⁅(⊤ : Subgroup G).lowerCentralSeries j, (⊤ : Subgroup G)⁆⁆ ≤
          (⊤ : Subgroup G).lowerCentralSeries (i + j + 2)
      rw [Subgroup.commutator_comm]
      exact hle

end

end

end CFSG
