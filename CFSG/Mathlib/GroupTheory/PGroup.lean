module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.Commutator.Finite
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Topology.Defs.Basic
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Gcd
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Lean.Elab.Tactic.Omega.MinNatAbs
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.GroupTheory.IndexNormal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.PGroup`

Lemmas about notions from `Mathlib.GroupTheory.PGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

theorem automorphism_two_group {Y : Type*} [Group Y] [Finite Y] [IsCyclic Y]
    (hY : IsPGroup 2 Y) : IsPGroup 2 (MulAut Y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hY.exists_card_eq
  rcases k with _ | k
  · apply IsPGroup.of_card (n := 0)
    rw [IsCyclic.card_mulAut, hk, pow_zero, Nat.totient_one]
  · apply IsPGroup.of_card (n := k)
    rw [IsCyclic.card_mulAut, hk, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]
    simp

open Subgroup in
theorem b6s_exists_normalizing {G : Type*} [Group G] [Finite G] {T N : Subgroup G}
    (hT : IsPGroup 2 T) (hNT : N ≤ T) (hne : N ≠ T) :
    ∃ t ∈ T, t ∉ N ∧ ∀ n ∈ N, t * n * t⁻¹ ∈ N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥T := hT.isNilpotent
  have hNC := Group.normalizerCondition_of_isNilpotent (G := ↥T)
  have hlt : N.subgroupOf T < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h1 => hne (le_antisymm hNT fun t ht => ?_)
    have : (⟨t, ht⟩ : ↥T) ∈ N.subgroupOf T := h1 ▸ mem_top _
    exact this
  obtain ⟨t, htN, htN'⟩ := exists_mem_notMem_of_lt (hNC _ hlt)
  refine ⟨t, t.2, htN', fun n hn => ?_⟩
  have := (mem_normalizer_iff.mp htN ⟨n, hNT hn⟩).mp hn
  exact this

theorem burnsideA315y_isPGroup_zpowers {G : Type} [Group G] {g : G} (hg : g ^ 4 = 1) :
    IsPGroup 2 (Subgroup.zpowers g) := by
  have hd : orderOf g ∣ 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact orderOf_dvd_of_pow_eq_one hg
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hm])

open scoped Pointwise in
theorem burnsideF4c_sylow_conj {G : Type*} [Group G] [Finite G] (S T : Subgroup G)
    (hS : IsPGroup 2 S) (hSi : ¬ 2 ∣ S.index) (hT : IsPGroup 2 T) (hTi : ¬ 2 ∣ T.index) :
    ∃ h : G, ∀ g : G, g ∈ T ↔ ∃ s ∈ S, h * s * h⁻¹ = g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S' : Sylow 2 G := hS.toSylow hSi
  let T' : Sylow 2 G := hT.toSylow hTi
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G S' T'
  refine ⟨h, fun g => ?_⟩
  have hT' : (T : Subgroup G) = MulAut.conj h • S := by
    have := congrArg (fun P : Sylow 2 G => (P : Subgroup G)) hh
    simpa [Sylow.coe_subgroup_smul, S', T', IsPGroup.toSylow_coe] using this.symm
  rw [hT', Subgroup.mem_smul_pointwise_iff_exists]
  simp [MulAut.smul_def, MulAut.conj_apply]

theorem cSide_isPGroup_ker_comp {X D A : Type*} [Group X] [Group D] [Group A] (ψ : X →* D)
    (φ : D →* A) (hψ : IsPGroup 2 ψ.ker) (hφ : IsPGroup 2 φ.ker) :
    IsPGroup 2 (φ.comp ψ).ker := by
  rw [← MonoidHom.comap_ker φ ψ]
  exact hφ.comap_of_ker_isPGroup ψ hψ

theorem cSide_orderOf_mk_of_odd {C : Type*} [Group C] {Q : Subgroup C} [Q.Normal]
    (hQ : IsPGroup 2 Q) {σ : C} (hσ : Odd (orderOf σ)) : orderOf (σ : C ⧸ Q) = orderOf σ := by
  refine Nat.dvd_antisymm ?_ ?_
  · simpa using orderOf_map_dvd (QuotientGroup.mk' Q) σ
  · set m := orderOf (σ : C ⧸ Q) with hm
    have hmem : σ ^ m ∈ Q := by
      rw [← QuotientGroup.eq_one_iff (σ ^ m), QuotientGroup.mk_pow, hm]
      exact pow_orderOf_eq_one _
    obtain ⟨k, hk⟩ := hQ ⟨σ ^ m, hmem⟩
    have hk' : (σ ^ m) ^ 2 ^ k = 1 := by
      simpa using congrArg (fun x : Q => (x : C)) hk
    have hdvd : orderOf σ ∣ m * 2 ^ k := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
      exact hk'
    exact (hσ.coprime_two_right.pow_right k).dvd_of_dvd_mul_right hdvd

theorem card_eq_two_of_isPGroup {K : Type} [Group K] [Finite K] [IsSimpleGroup K]
    (hp : IsPGroup 2 K) : Nat.card K = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent K := hp.isNilpotent
  let : CommGroup K := instCommGroupOfIsSimpleGroupOfIsNilpotent
  have hpr : (Nat.card K).Prime := IsSimpleGroup.prime_card
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp hp
  rw [hn] at hpr ⊢
  rcases n with _ | n
  · exact absurd hpr (by norm_num)
  · rcases n with _ | n
    · rfl
    · exfalso
      have hd : 2 ∣ 2 ^ (n + 1 + 1) := dvd_pow_self 2 (by omega)
      rcases hpr.eq_one_or_self_of_dvd 2 hd with h | h
      · norm_num at h
      · have : 4 ≤ 2 ^ (n + 1 + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega

theorem card_le_of_card_eq {G : Type*} [Group G] [Finite G] {k m : ℕ} (hm : Odd m)
    (hG : Nat.card G = 2 ^ k * m) {K : Subgroup G} (hK : IsPGroup 2 K) : Nat.card K ≤ 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hK
  have hdvd : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  rw [hj, hG] at hdvd
  have hcop : Nat.Coprime (2 ^ j) m :=
    Nat.Coprime.pow_left j (Nat.coprime_two_left.2 hm)
  have h2 : 2 ^ j ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right hdvd
  rw [hj]
  exact Nat.le_of_dvd (by positivity) h2

theorem card_le_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {P K : Subgroup G} (hPK : P ≤ K) (hP : IsPGroup p P) :
    Nat.card P ≤ p ^ (Nat.card K).factorization p := by
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  have hdvd : p ^ n ∣ Nat.card K := hn ▸ Subgroup.card_dvd_of_le hPK
  rw [hn]
  exact Nat.pow_le_pow_right hp.out.pos
    ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hdvd)

theorem card_le_of_perm_six {K : Subgroup (Equiv.Perm (Fin 6))} (hK2 : IsPGroup 2 K) :
    Nat.card K ≤ 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card.mp hK2)
  have hdvd : 2 ^ n ∣ 720 := by
    rw [← hn, show (720 : ℕ) = Nat.card (Equiv.Perm (Fin 6)) by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl]
    exact Subgroup.card_subgroup_dvd_card K
  have hn4 : n ≤ 4 := by
    by_contra h
    have : 2 ^ 5 ∣ 720 := (pow_dvd_pow 2 (by omega)).trans hdvd
    norm_num at this
  rw [hn]
  calc 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn4
    _ = 16 := by norm_num

open Equiv Subgroup in
theorem card_modEq_inf_centralizer {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {D V : Subgroup G} (hD : IsPGroup p D)
    (hDV : D ≤ normalizer (V : Set G)) :
    Nat.card V ≡ Nat.card (V ⊓ centralizer (D : Set G) : Subgroup G) [MOD p] := by
  classical
  let _ : MulDistribMulAction D V :=
    { smul := fun t k => ⟨t * k * t⁻¹, (Subgroup.mem_normalizer_iff.mp (hDV t.2) k).mp k.2⟩
      one_smul := fun k => Subtype.ext (by change (1 : G) * k * 1⁻¹ = k; group)
      mul_smul := fun s t k => Subtype.ext (by
        change (s * t : G) * k * (s * t : G)⁻¹ = s * (t * k * (t : G)⁻¹) * (s : G)⁻¹
        group)
      smul_mul := fun t k l => Subtype.ext (by
        change (t : G) * (k * l) * (t : G)⁻¹ = (t * k * (t : G)⁻¹) * (t * l * (t : G)⁻¹)
        group)
      smul_one := fun t => Subtype.ext (by change (t : G) * 1 * (t : G)⁻¹ = 1; group) }
  have key := hD.card_modEq_card_fixedPoints V
  have hfix : ∀ a : MulAction.fixedPoints D V, ∀ g : D, (g : G) * (a.1 : G) * (g : G)⁻¹ = a.1 :=
    fun a g => congrArg Subtype.val (a.2 g)
  have h1 : ∀ a : MulAction.fixedPoints D V, (a.1 : G) ∈ V ⊓ centralizer (D : Set G) := by
    intro a
    refine mem_inf.mpr ⟨a.1.2, mem_centralizer_iff.mpr fun g hg => ?_⟩
    have h2 := hfix a ⟨g, hg⟩
    calc g * (a.1 : G) = g * a.1 * g⁻¹ * g := by group
      _ = (a.1 : G) * g := by rw [show g * (a.1 : G) * g⁻¹ = a.1 from h2]
  have h3 : ∀ a : ↥(V ⊓ centralizer (D : Set G)),
      (⟨(a : G), (mem_inf.mp a.2).1⟩ : V) ∈ MulAction.fixedPoints D V := by
    intro a g
    have hac : (a : G) ∈ centralizer (D : Set G) := (mem_inf.mp a.2).2
    have hga := mem_centralizer_iff.mp hac g g.2
    apply Subtype.ext
    change (g : G) * (a : G) * (g : G)⁻¹ = a
    calc (g : G) * (a : G) * (g : G)⁻¹ = (a : G) * g * (g : G)⁻¹ := by rw [← hga]
      _ = a := by group
  have heq : Nat.card (MulAction.fixedPoints D V) =
      Nat.card (V ⊓ centralizer (D : Set G) : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun a => ⟨(a.1 : G), h1 a⟩
        invFun := fun a => ⟨⟨(a : G), (mem_inf.mp a.2).1⟩, h3 a⟩
        left_inv := fun a => rfl
        right_inv := fun a => rfl }
  rw [heq] at key
  exact key

theorem card_pSub_le_vp {K : Type} [Group K] [Finite K] {q : ℕ} (hq : q.Prime)
    {W H : Subgroup K} (hHW : H ≤ W) (hH : IsPGroup q H) :
    Nat.card H ≤ q ^ (Nat.card W).factorization q := by
  have := Fact.mk hq
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hdvd : Nat.card H ∣ Nat.card W := Subgroup.card_dvd_of_le hHW
  have hWne : Nat.card W ≠ 0 := Nat.card_pos.ne'
  have hk2 : q ^ k ∣ Nat.card W := by rw [← hk]; exact hdvd
  have hk' := (Nat.Prime.pow_dvd_iff_le_factorization hq hWne).mp hk2
  rw [hk]
  exact Nat.pow_le_pow_right hq.pos hk'

theorem commute_of_card_le_nine {Z : Type*} [Group Z] [Finite Z] (hZ : IsPGroup 3 Z)
    (h9 : Nat.card Z ≤ 9) (a b : Z) : a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hZ
  have hk2 : k ≤ 2 := by
    by_contra h
    have : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k
  · have : Subsingleton Z := (Nat.card_eq_one_iff_unique.mp (by simpa using hk)).1
    exact Subsingleton.elim _ _
  · have : IsCyclic Z := isCyclic_of_prime_card (by simpa using hk)
    exact (IsCyclic.isMulCommutative (α := Z)).is_comm.comm a b
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hk).is_comm.comm a b

theorem commute_of_isPGroup_two {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hS : IsPGroup 2 S) (a b : S) : a * b = b * a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nontrivial ↥(Subgroup.center S) := hS.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact absurd h ((Subgroup.nontrivial_iff_ne_bot _).1 hc)
  · have hb : b ∈ Subgroup.center S := by rw [h]; trivial
    exact (Subgroup.mem_center_iff.1 hb a)

theorem coprime_card_of_isPGroup_two {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {T : Subgroup G} (hT : IsPGroup 2 T) : Nat.Coprime p (Nat.card T) := by
  obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.1 hT
  exact Nat.Coprime.coprime_dvd_right hn
    (Nat.Coprime.pow_right n ((Nat.coprime_primes hp Nat.prime_two).2 hp2))

theorem coprime_three_card {H : Type*} [Group H] [Finite H] {T : Subgroup H}
    (hT : IsPGroup 2 T) :
    Nat.Coprime 3 (Nat.card T) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hT.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_right k (by norm_num)

theorem dvd_card_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {P : Subgroup G}
    (hP : IsPGroup p ↥P) (h1 : P ≠ ⊥) : p ∣ Nat.card P := by
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  rcases k with _ | k
  · rw [pow_zero] at hk
    exact absurd (Subgroup.eq_bot_of_card_eq _ hk) h1
  · rw [hk]
    exact dvd_pow_self p (Nat.succ_ne_zero k)

theorem e34_pGroup_zpowers {G : Type*} [Group G] {p : ℕ} {x : G} {k : ℕ} (h : x ^ (p ^ k) = 1) :
    IsPGroup p (Subgroup.zpowers x) := by
  rw [isPGroup_iff_orderOf_dvd_pow]
  intro g
  exact ⟨k, by
    rw [← Subgroup.orderOf_coe]
    exact (orderOf_dvd_of_mem_zpowers g.2).trans (orderOf_dvd_of_pow_eq_one h)⟩

theorem eq_bot_of_commutator_eq_self_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (Q : Subgroup G) (hQ : IsPGroup p Q) (hperf : ⁅Q, Q⁆ = Q) : Q = ⊥ := by
  by_contra hne
  have hnt : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hne
  have hnil : Group.IsNilpotent Q := hQ.isNilpotent
  have hp : Group.IsPerfect Q := Subgroup.isPerfect_iff.mpr hperf
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial Q).ne (Group.isPerfect_def.mp hp)

theorem eq_bot_of_isPGroup_of_coprime {A : Type*} [Group A] [Finite A] {H : Subgroup A}
    (hH : IsPGroup 2 H) (hodd : Nat.Coprime 2 (Nat.card H)) : H = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hH
  rw [hn] at hodd
  have hn0 : n = 0 := by
    by_contra h0
    have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 h0
    exact absurd (Nat.Coprime.eq_one_of_dvd hodd h2) (by norm_num)
  rw [hn0, pow_zero] at hn
  exact Subgroup.eq_bot_of_card_eq H hn

theorem eq_bot_of_isPGroup_of_perfect {G : Type*} [Group G] [Finite G]
    {L : Subgroup G} (hL2 : IsPGroup 2 ↥L) (hL : ⁅L, L⁆ = L) : L = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥L := hL2.isNilpotent
  have : Group.IsPerfect ↥L := Subgroup.isPerfect_iff.mpr hL
  by_contra hne
  have : Nontrivial ↥L := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  exact Group.IsPerfect.not_isSolvable (G := ↥L) inferInstance

theorem eq_bot_of_isPGroup_two_of_le_odd {G : Type*} [Group G] [Finite G] {R C : Subgroup G}
    (hR : IsPGroup 2 ↥R) (hle : R ≤ C) (hodd : Odd (Nat.card C)) : R = ⊥ := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hR
  have hdvd : Nat.card R ∣ Nat.card C := Subgroup.card_dvd_of_le hle
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hne
    have h3 : 2 ∣ Nat.card C := h2.trans hdvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h3)
  rw [hk0, pow_zero] at hk
  exact Subgroup.eq_bot_of_card_eq R hk

theorem eq_bot_of_normal_of_isPGroup {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hperf : commutator S = ⊤) {P : Subgroup S} (hP : P.Normal) (hP2 : IsPGroup 2 ↥P) :
    P = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P with h | h
  · exact h
  · exfalso
    have hS : IsPGroup 2 S := by
      rw [h] at hP2
      exact hP2.of_equiv Subgroup.topEquiv
    have hnt : Nontrivial S := IsSimpleGroup.toNontrivial
    have hZ := hS.center_nontrivial
    have hZtop : Subgroup.center S = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h' | h'
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hZ
        rw [h', Subgroup.mem_bot] at ha hb
        exact absurd (Subtype.ext (ha.trans hb.symm)) hab
      · exact h'
    have hcomm : commutator S = ⊥ := by
      rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      rw [Subgroup.mem_centralizer_iff]
      intro y _
      exact Subgroup.mem_center_iff.mp (hZtop ▸ Subgroup.mem_top x) y
    obtain ⟨a, b, hab⟩ := hnt
    apply hab
    have h1 : (⊤ : Subgroup S) = ⊥ := hperf.symm.trans hcomm
    have ha : a ∈ (⊥ : Subgroup S) := h1 ▸ Subgroup.mem_top a
    have hb : b ∈ (⊥ : Subgroup S) := h1 ▸ Subgroup.mem_top b
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]

open scoped commutatorElement Pointwise in
open Subgroup in
theorem eq_bot_of_perfect_of_isPGroup {G : Type*} [Group G] [Finite G] {B : Subgroup G}
    (hB : ⁅B, B⁆ = B) (hB2 : IsPGroup 2 B) : B = ⊥ := by
  have := Fact.mk Nat.prime_two
  have : Group.IsNilpotent B := hB2.isNilpotent
  have htop : commutator B = ⊤ := by
    apply map_injective B.subtype_injective
    rw [map_subtype_commutator, hB, ← MonoidHom.range_eq_map, range_subtype]
  have hder : ∀ n, Subgroup.derivedSeries B n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Subgroup.derivedSeries_succ, ih, ← _root_.commutator_def, htop]
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := B)
  rw [hder] at hn
  rw [eq_bot_iff]
  intro x hx
  have hx' : (⟨x, hx⟩ : B) ∈ (⊥ : Subgroup B) := hn ▸ mem_top _
  rw [mem_bot] at hx' ⊢
  exact congrArg Subtype.val hx'

theorem eq_of_inf_normalizer_le {G : Type} [Group G] [Finite G] {A Q : Subgroup G}
    (hA : IsPGroup 2 A) (hQA : Q ≤ A) (h : A ⊓ Subgroup.normalizer (Q : Set G) ≤ Q) :
    Q = A := by
  have : Group.IsNilpotent ↥A := hA.isNilpotent
  have hself : Subgroup.normalizer ((Q.subgroupOf A : Subgroup ↥A) : Set ↥A) = Q.subgroupOf A := by
    refine le_antisymm (fun x hx => ?_) Subgroup.le_normalizer
    rw [← Subgroup.subgroupOf_normalizer_eq hQA, Subgroup.mem_subgroupOf] at hx
    exact Subgroup.mem_subgroupOf.2 (h ⟨x.2, hx⟩)
  have htop := normalizerCondition_iff_only_full_group_self_normalizing.1
    Group.normalizerCondition_of_isNilpotent _ hself
  exact le_antisymm hQA (Subgroup.subgroupOf_eq_top.1 htop)

theorem eq_of_le_of_odd {Γ : Type*} [Group Γ] [Finite Γ] {P Q : Subgroup Γ} (hPQ : P ≤ Q)
    (hQ : IsPGroup 2 ↥Q) (hP : ¬ 2 ∣ P.index) : P = Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm hPQ
  have h1 : ¬ 2 ∣ P.relIndex Q := fun h2 => hP (h2.trans (Subgroup.relIndex_dvd_index_of_le hPQ))
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
  have h2 : P.relIndex Q ∣ 2 ^ n := by
    rw [← hn]
    exact Dvd.intro _ (Subgroup.relIndex_mul_card (H := P) (K := Q))
  obtain ⟨m, -, hm'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  have hm0 : m = 0 := by
    by_contra hm0
    exact h1 (hm' ▸ dvd_pow_self 2 hm0)
  rw [hm0, pow_zero] at hm'
  exact Subgroup.relIndex_eq_one.mp hm'

theorem eq_one_of_isPGroup_of_pow_two {X : Type*} [Group X] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {Q : Subgroup X} (hQ : IsPGroup p Q) {x : X} (hxQ : x ∈ Q)
    {k : ℕ} (hk : x ^ (2 ^ k) = 1) : x = 1 := by
  obtain ⟨m, hm⟩ := hQ ⟨x, hxQ⟩
  have hm' : x ^ (p ^ m) = 1 := congrArg Subtype.val hm
  have hcop : Nat.Coprime (2 ^ k) (p ^ m) :=
    Nat.Coprime.pow k m ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have h1 : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x ∣ p ^ m := orderOf_dvd_of_pow_eq_one hm'
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem eq_one_of_isPGroup_three_two {X : Type*} [Group X] {P T : Subgroup X}
    (hP : IsPGroup 3 P) (hT : IsPGroup 2 T) {x : X} (hxP : x ∈ P) (hxT : x ∈ T) : x = 1 := by
  obtain ⟨i, hi⟩ := hP ⟨x, hxP⟩
  obtain ⟨j, hj⟩ := hT ⟨x, hxT⟩
  have h1 : orderOf x ∣ 3 ^ i := orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hi)
  have h2 : orderOf x ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hj)
  have hcop : Nat.Coprime (3 ^ i) (2 ^ j) := Nat.Coprime.pow i j (by norm_num)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

open Subgroup in
theorem eq_one_of_isPGroup_zpowers_of_odd {X : Type} [Group X] [Finite X] {z : X}
    (h2 : IsPGroup 2 (zpowers z)) (hodd : Odd (orderOf z)) : z = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := h2.exists_card_eq
  rw [Nat.card_zpowers] at hn
  rcases n with _ | n
  · rw [pow_zero] at hn
    exact orderOf_eq_one_iff.mp hn
  · rw [hn, pow_succ] at hodd
    exact absurd hodd (by simp [Nat.odd_mul])

theorem eq_one_of_mem_of_mem_odd {G : Type*} [Group G] [Finite G] {S C : Subgroup G}
    (hS : IsPGroup 2 S) (hC : Odd (Nat.card C)) {c : G} (hcS : c ∈ S) (hcC : c ∈ C) : c = 1 := by
  obtain ⟨k, hk⟩ := hS ⟨c, hcS⟩
  have h1 : orderOf c ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
  have h2 : orderOf c ∣ Nat.card C := by
    have := orderOf_dvd_natCard (⟨c, hcC⟩ : C)
    rwa [Subgroup.orderOf_mk] at this
  have hcop : Nat.Coprime (2 ^ k) (Nat.card C) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hC)
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hcop) h2
  exact orderOf_eq_one_iff.mp this

theorem eq_one_of_mem_of_mem_of_coprime {G : Type*} [Group G] {r : ℕ} {P L : Subgroup G}
    (hP : IsPGroup r P) (hL : Nat.Coprime r (Nat.card L)) {x : G} (hxP : x ∈ P) (hxL : x ∈ L) :
    x = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hxP⟩
  have h1 : orderOf x ∣ r ^ k :=
    orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
  rw [← orderOf_eq_one_iff]
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 (hL.pow_left k))
    (Subgroup.orderOf_dvd_natCard L hxL)

theorem eq_one_of_odd_orderOf_of_isPGroup {A : Type*} [Group A] (hA : IsPGroup 2 A) {φ : A}
    (hφ : Odd (orderOf φ)) : φ = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hA φ
  rcases k with _ | k
  · rwa [pow_zero, orderOf_eq_one_iff] at hk
  · exfalso
    rw [hk, pow_succ] at hφ
    exact Nat.not_even_iff_odd.2 hφ (even_two.mul_left _)

theorem eq_one_of_pgroup_of_odd {Y : Type} [Group Y] [Finite Y] {P O : Subgroup Y}
    (hP : IsPGroup 2 P) (hO : Odd (Nat.card O)) {o : Y} (hoP : o ∈ P) (hoO : o ∈ O) : o = 1 := by
  obtain ⟨n, hn⟩ := hP ⟨o, hoP⟩
  have h1 : o ^ (2 ^ n) = 1 := congrArg Subtype.val hn
  have h2 : orderOf o ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one h1
  have h3 : orderOf o ∣ Nat.card O := Subgroup.orderOf_dvd_natCard O hoO
  have hcop : Nat.Coprime (2 ^ n) (Nat.card O) :=
    (Nat.coprime_two_left.2 hO).pow_left n
  have h4 : orderOf o ∣ Nat.gcd (2 ^ n) (Nat.card O) := Nat.dvd_gcd h2 h3
  rw [hcop] at h4
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h4)

theorem eq_one_of_pow_eq_one_of_isPGroup {H : Type*} [Group H] {C : Subgroup H} (hC : IsPGroup 3 C)
    {x : H} (hx : x ∈ C) {p : ℕ} (hp3 : Nat.Coprime 3 p) (hxp : x ^ p = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hC ⟨x, hx⟩
  have hk' : x ^ 3 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h1 := orderOf_dvd_of_pow_eq_one hk'
  have h2 := orderOf_dvd_of_pow_eq_one hxp
  have hcop : Nat.Coprime (3 ^ k) p := Nat.Coprime.pow_left k hp3
  have : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  exact orderOf_eq_one_iff.mp this

theorem eq_one_of_pow_five_of_isPGroup {K : Type*} [Group K] {P : Subgroup K}
    (hP : IsPGroup 2 P) {x : K} (hx : x ∈ P) (h5 : x ^ 5 = 1) : x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP ⟨x, hx⟩
  have hk' : orderOf x = 2 ^ k := (Subgroup.orderOf_coe (⟨x, hx⟩ : P)).trans hk
  have h1 : orderOf x ∣ 5 := orderOf_dvd_of_pow_eq_one h5
  rw [hk'] at h1
  have hk0 : k = 0 := by
    by_contra hne
    have : 2 ∣ 5 := (dvd_pow_self 2 hne).trans h1
    omega
  rw [hk0, pow_zero] at hk'
  exact orderOf_eq_one_iff.mp hk'

open scoped commutatorElement in
theorem eq_top_of_isPGroup_quotient {Y : Type*} [Group Y] [Finite Y] (hperf : commutator Y = ⊤)
    (N' : Subgroup Y) [N'.Normal] (hp : IsPGroup 2 (Y ⧸ N')) : N' = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hperf' : commutator (Y ⧸ N') = ⊤ := by
    rw [_root_.commutator_def, ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N'),
      ← Subgroup.map_commutator, ← _root_.commutator_def, hperf]
  have hlcs : ∀ n, (⊤ : Subgroup (Y ⧸ N')).lowerCentralSeries n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Subgroup.lowerCentralSeries_succ, ih, ← _root_.commutator_def, hperf']
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hp.isNilpotent
  rw [hlcs] at hn
  rw [eq_top_iff]
  intro y _
  have : (y : Y ⧸ N') ∈ (⊤ : Subgroup (Y ⧸ N')) := Subgroup.mem_top _
  rw [hn, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at this
  exact this

theorem exists_central_involution_of_two_group (G : Type*) [Group G] [Finite G]
    [Nontrivial G] (htwogroup : IsPGroup 2 G) :
    ∃ involution : G, orderOf involution = 2 ∧ involution ∈ Subgroup.center G := by
  have := htwogroup.center_nontrivial
  have hcenter : IsPGroup 2 (Subgroup.center G) := htwogroup.to_subgroup _
  have hcardne : Nat.card (Subgroup.center G) ≠ 1 := by
    intro hone
    have hsubsingleton := (Nat.card_eq_one_iff_unique.mp hone).1
    obtain ⟨first, second, hne⟩ := exists_pair_ne (Subgroup.center G)
    exact hne (hsubsingleton.elim first second)
  obtain hcard | hdivides := hcenter.card_eq_or_dvd
  · exact False.elim (hcardne hcard)
  · obtain ⟨involution, horder⟩ := exists_prime_orderOf_dvd_card' 2 hdivides
    exact ⟨involution, (Subgroup.orderOf_coe involution).trans horder,
      involution.property⟩

theorem exists_centralized_ne_one {G : Type*} [Group G] [Finite G] {T D : Subgroup G}
    (hT2 : IsPGroup 2 T) (hD2 : IsPGroup 2 D) (hDne : D ≠ ⊥)
    (hTD : ∀ t ∈ T, ∀ d ∈ D, t * d * t⁻¹ ∈ D) :
    ∃ b ∈ D, b ≠ 1 ∧ ∀ t ∈ T, t * b * t⁻¹ = b := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MulAction ↥T ↥D :=
    { smul := fun t d => ⟨(t : G) * d * (t : G)⁻¹, hTD t t.2 d d.2⟩
      one_smul := fun d => Subtype.ext (by
        show (((1 : ↥T) : G)) * (d : G) * (((1 : ↥T) : G))⁻¹ = d
        simp)
      mul_smul := fun a b d => Subtype.ext (by
        show (((a * b : ↥T) : G)) * (d : G) * (((a * b : ↥T) : G))⁻¹ =
          (a : G) * ((b : G) * (d : G) * (b : G)⁻¹) * (a : G)⁻¹
        simp [mul_assoc]) }
  have hdvd : 2 ∣ Nat.card ↥D := by
    rcases hD2.card_eq_or_dvd with h | h
    · exact absurd (Subgroup.card_eq_one.mp h) hDne
    · exact h
  have h1 : (⟨1, D.one_mem⟩ : ↥D) ∈ MulAction.fixedPoints ↥T ↥D := by
    rw [MulAction.mem_fixedPoints]
    intro t
    exact Subtype.ext (by
      show (t : G) * 1 * (t : G)⁻¹ = 1
      simp)
  obtain ⟨b, hb, hb1⟩ := hT2.exists_fixed_point_of_prime_dvd_card_of_fixed_point ↥D hdvd h1
  rw [MulAction.mem_fixedPoints] at hb
  refine ⟨b, b.2, fun h => hb1 (Subtype.ext h.symm), fun t ht => ?_⟩
  exact congrArg Subtype.val (hb ⟨t, ht⟩)

theorem exists_conj_le_of_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {Q E : Subgroup G} (hQ : Nat.card Q = p ^ (Nat.card G).factorization p)
    (hE : IsPGroup p E) : ∃ g : G, ∀ e ∈ E, g⁻¹ * e * g ∈ Q := by
  let S0 : Sylow p G := Sylow.ofCard Q hQ
  obtain ⟨S, hS⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S0 S
  refine ⟨g, fun e he => ?_⟩
  have hmem : e ∈ ((g • S0 : Sylow p G) : Subgroup G) := by
    rw [hg]
    exact hS he
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv] at hmem
  exact hmem

theorem exists_conj_le_of_card_dvd {Γ : Type*} [Group Γ] [Finite Γ] {p : ℕ} [Fact p.Prime]
    (T : Subgroup Γ) (hT : p ^ (Nat.card Γ).factorization p ∣ Nat.card T) {A : Subgroup Γ}
    (hA : IsPGroup p A) : ∃ c : Γ, ∀ x ∈ A, c * x * c⁻¹ ∈ T := by
  classical
  have hTΓ : Nat.card T ∣ Nat.card Γ := Subgroup.card_subgroup_dvd_card T
  have hfac : (Nat.card T).factorization p = (Nat.card Γ).factorization p := by
    have h1 : (Nat.card T).factorization p ≤ (Nat.card Γ).factorization p :=
      ((Nat.factorization_le_iff_dvd (Nat.card_pos.ne') (Nat.card_pos.ne')).2 hTΓ) p
    have h2 : (Nat.card Γ).factorization p ≤ (Nat.card T).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization Fact.out (Nat.card_pos.ne')).1 hT
    exact le_antisymm h1 h2
  obtain ⟨P⟩ : Nonempty (Sylow p T) := inferInstance
  set P' : Subgroup Γ := (P : Subgroup T).map T.subtype with hP'
  have hP'card : Nat.card P' = p ^ (Nat.card Γ).factorization p := by
    have h1 : Nat.card P' = Nat.card (P : Subgroup T) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ T.subtype_injective).symm.toEquiv
    rw [h1, P.card_eq_multiplicity, hfac]
  let Q₀ : Sylow p Γ := Sylow.ofCard P' hP'card
  obtain ⟨Q, hQ⟩ := hA.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ Q₀ Q
  refine ⟨g⁻¹, fun x hx => ?_⟩
  have hxQ : x ∈ (Q : Subgroup Γ) := hQ hx
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxQ
  have hQ₀ : ((Q₀ : Subgroup Γ)) = P' := rfl
  rw [hQ₀] at hxQ
  obtain ⟨t, -, ht⟩ := hxQ
  have h2 : g⁻¹ * x * g = (t : Γ) := by
    have : (MulAut.conj g)⁻¹ • x = g⁻¹ * x * g := by
      simp [MulAut.smul_def]
    rw [← this, ← ht]
    rfl
  rw [inv_inv, h2]
  exact t.2

theorem exists_conj_le_of_card_le {G : Type*} [Group G] [Finite G] {S : Subgroup G}
    (hS : IsPGroup 2 S) (hmax : ∀ R : Subgroup G, IsPGroup 2 R → Nat.card R ≤ Nat.card S)
    {X : Subgroup G} (hX : IsPGroup 2 X) : ∃ c : G, ∀ x ∈ X, c * x * c⁻¹ ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨R, hXR⟩ := hX.exists_le_sylow
  obtain ⟨R₂, hSR⟩ := hS.exists_le_sylow
  have hR₂ : (R₂ : Subgroup G) = S :=
    (Subgroup.eq_of_le_of_card_ge hSR (hmax R₂ R₂.isPGroup)).symm
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G R R₂
  refine ⟨c, fun x hx => ?_⟩
  have h2 : c * x * c⁻¹ ∈ ((c • R : Sylow 2 G) : Subgroup G) := by
    rw [Sylow.coe_subgroup_smul]
    exact ⟨x, hXR hx, rfl⟩
  rw [hc, hR₂] at h2
  exact h2

theorem exists_conj_le_of_isPGroup_of_not_dvd_relIndex {Γ : Type*} [Group Γ] [Finite Γ] {r : ℕ}
    [hr : Fact r.Prime] {C N' A : Subgroup Γ} (hA : A ≤ C) (hAp : IsPGroup r A)
    (hI : ¬ r ∣ N'.relIndex C) : ∃ u ∈ C, ∀ x ∈ A, u * x * u⁻¹ ∈ N' := by
  classical
  set N := N'.subgroupOf C
  set A' : Subgroup C := A.subgroupOf C
  have hA'p : IsPGroup r A' := by
    rintro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := hAp ⟨(g : Γ), hg⟩
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    have := congrArg (fun y : A => (y : Γ)) hk
    simpa using this
  have hcardQ : ¬ r ∣ Nat.card (C ⧸ N) := hI
  obtain ⟨Q, hQ⟩ := hA'p.nonempty_fixed_point_of_prime_not_dvd_card (C ⧸ N) hcardQ
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective Q
  refine ⟨(z : Γ)⁻¹, inv_mem z.2, fun x hx => ?_⟩
  have hxC : x ∈ C := hA hx
  set x' : C := ⟨x, hxC⟩
  have hx' : x' ∈ A' := hx
  have hfix := hQ ⟨x', hx'⟩
  change ((x' * z : C) : C ⧸ N) = (z : C ⧸ N) at hfix
  rw [QuotientGroup.eq] at hfix
  have h1 : (x' * z)⁻¹ * z ∈ N := hfix
  have h2 : z⁻¹ * x' * z ∈ N := by
    have := inv_mem h1
    simpa [mul_assoc] using this
  have h3 := Subgroup.mem_subgroupOf.1 h2
  simpa [mul_assoc] using h3

open scoped Matrix Pointwise in
open Subgroup in
theorem exists_conj_le_of_max {X : Type} [Group X] [Finite X] {K P R : Subgroup X} (hPK : P ≤ K)
    (hRK : R ≤ K) (hP : IsPGroup 2 P) (hR : IsPGroup 2 R)
    (hmax : ∀ R : Subgroup X, IsPGroup 2 R → P ≤ R → R ≤ K → R = P) :
    ∃ k ∈ K, ∀ x ∈ R, k⁻¹ * x * k ∈ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P' : Sylow 2 K :=
    { toSubgroup := P.subgroupOf K
      maximal_isPGroup := ⟨hP.comap_subtype, by
        intro R₁ hR₁ hle
        have hR' : IsPGroup 2 (R₁.map K.subtype) := hR₁.map _
        have hPR : P ≤ R₁.map K.subtype := fun x hx => ⟨⟨x, hPK hx⟩, hle hx, rfl⟩
        have h := hmax _ hR' hPR (map_subtype_le R₁)
        intro x hx
        have : (x : X) ∈ R₁.map K.subtype := ⟨x, hx, rfl⟩
        rw [h] at this
        exact this⟩ }
  obtain ⟨Q', hQ'⟩ := (hR.comap_subtype (K := K)).exists_le_sylow
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K P' Q'
  refine ⟨k, k.2, fun x hx => ?_⟩
  have h1 : (⟨x, hRK hx⟩ : K) ∈ (Q' : Subgroup K) :=
    hQ' (show (⟨x, hRK hx⟩ : K) ∈ R.subgroupOf K from hx)
  rw [← hk, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨b, hb, hbx⟩ := h1
  rw [MulAut.smul_def, MulAut.conj_apply] at hbx
  have hb' : ((b : K) : X) ∈ P := hb
  have hkx : (k : X)⁻¹ * x * k = b := by
    have := congrArg Subtype.val hbx
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
    rw [← this]
    group
  rw [hkx]
  exact hb'

theorem exists_conj_le_of_two {Y : Type*} [Group Y] [Finite Y] {P S : Subgroup Y}
    (hP : IsPGroup 2 P) (hidx : ¬ 2 ∣ P.index) (hS : IsPGroup 2 S) :
    ∃ g : Y, ∀ s ∈ S, g * s * g⁻¹ ∈ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P' : Sylow 2 Y := hP.toSylow hidx
  obtain ⟨Q, hQ⟩ := hS.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y Q P'
  refine ⟨g, fun s hs => ?_⟩
  have hs' : s ∈ (Q : Subgroup Y) := hQ hs
  have h1 : g * s * g⁻¹ ∈ ((g • Q : Sylow 2 Y) : Subgroup Y) := by
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hs'
  rw [hg] at h1
  exact h1

open scoped Pointwise in
theorem exists_conj_le_sylow_of_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P K : Subgroup G) (hP : Nat.card P = p ^ (Nat.card G).factorization p)
    (hK : IsPGroup p K) : ∃ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ P := by
  obtain ⟨Q, hKQ⟩ := hK.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q (Sylow.ofCard P hP)
  have hP' : (P : Subgroup G) = MulAut.conj g • (Q : Subgroup G) := by
    have := congrArg (fun S : Sylow p G => (S : Subgroup G)) hg
    simpa [Sylow.coe_subgroup_smul, Sylow.coe_ofCard] using this.symm
  refine ⟨g, fun k hk => ?_⟩
  rw [hP']
  exact (Subgroup.mem_smul_pointwise_iff_exists _ (MulAut.conj g) _).2
    ⟨k, hKQ hk, by simp [MulAut.smul_def]⟩

theorem exists_conj_map_le {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} (hH : ¬ p ∣ H.index) {P : Subgroup G} (hP : IsPGroup p P) :
    ∃ g : G, P.map (MulAut.conj g).toMonoidHom ≤ H := by
  obtain ⟨S₀⟩ : Nonempty (Sylow p H) := inferInstance
  set S := (S₀ : Subgroup H).map H.subtype
  have hS : IsPGroup p S := S₀.isPGroup.map H.subtype
  have hSi : ¬ p ∣ S.index := by
    rw [Subgroup.index_map_subtype]
    exact fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim S₀.not_dvd_index hH
  obtain ⟨Q, hPQ⟩ := hP.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q (hS.toSylow hSi)
  refine ⟨g, ?_⟩
  calc P.map (MulAut.conj g).toMonoidHom ≤ (Q : Subgroup G).map (MulAut.conj g).toMonoidHom :=
        Subgroup.map_mono hPQ
    _ = S := by
        have h := congrArg (fun T : Sylow p G => (T : Subgroup G)) hg
        simp only [Sylow.coe_subgroup_smul, IsPGroup.toSylow_coe] at h
        rw [← h, Subgroup.pointwise_smul_def]
        rfl
    _ ≤ H := Subgroup.map_subtype_le _

theorem exists_conj_mem_of_card_eq {X : Type*} [Group X] [Finite X] {r : ℕ} [Fact r.Prime]
    (H : Subgroup X) (hH : Nat.card H = r ^ (Nat.card X).factorization r) {y : X}
    (hy : IsPGroup r (Subgroup.zpowers y)) : ∃ g : X, g⁻¹ * y * g ∈ H := by
  obtain ⟨Q, hQ⟩ := hy.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X (Sylow.ofCard H hH) Q
  have hyQ : y ∈ (Q : Subgroup X) := hQ (Subgroup.mem_zpowers y)
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hyQ
  refine ⟨g, ?_⟩
  have hmem : (MulAut.conj g)⁻¹ • y ∈ H := hyQ
  rw [MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv] at hmem
  exact hmem

open scoped Pointwise in
theorem exists_conj_mem_of_index {G : Type*} [Group G] [Finite G] {P : Subgroup G}
    (hP : IsPGroup 2 P) (hidx : ¬ 2 ∣ P.index) {e : G} (he : e ^ 2 = 1) :
    ∃ g : G, g * e * g⁻¹ ∈ P := by
  by_cases h1 : e = 1
  · exact ⟨1, by rw [h1, mul_one, inv_one, mul_one]; exact P.one_mem⟩
  have hord : orderOf e = 2 := orderOf_eq_prime he h1
  have hE : IsPGroup 2 (Subgroup.zpowers e) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hord, pow_one])
  obtain ⟨Q, hQ⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q (hP.toSylow hidx)
  refine ⟨g, ?_⟩
  have h2 : MulAut.conj g • e ∈ MulAut.conj g • (Q : Subgroup G) :=
    Subgroup.smul_mem_pointwise_smul e _ _ (hQ (Subgroup.mem_zpowers e))
  rw [← Sylow.coe_subgroup_smul, hg, IsPGroup.toSylow_coe, MulAut.smul_def,
    MulAut.conj_apply] at h2
  exact h2

theorem exists_conj_of_sylow_two {G : Type*} [Group G] [Finite G] {P Q : Subgroup G}
    (hP : IsPGroup 2 P) (hPi : ¬ 2 ∣ P.index) (hQ : IsPGroup 2 Q) (hQi : ¬ 2 ∣ Q.index) :
    ∃ g : G, P.map (MulAut.conj g).toMonoidHom = Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let SP : Sylow 2 G := hP.toSylow hPi
  let SQ : Sylow 2 G := hQ.toSylow hQi
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G SP SQ
  refine ⟨g, ?_⟩
  have h1 := congrArg (fun X : Sylow 2 G => (X : Subgroup G)) hg
  simp only [Sylow.coe_subgroup_smul] at h1
  exact h1

theorem exists_cube_root {D : Type*} [Group D] [Finite D] (hD : IsPGroup 2 D) :
    ∃ m : ℕ, ∀ x : D, (x ^ m) ^ 3 = x := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hD
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : Nat.card D = 1 := by simpa using hn
    have : Subsingleton D := (Nat.card_eq_one_iff_unique.mp h1).1
    exact ⟨0, fun x => by rw [Subsingleton.elim x 1]; simp⟩
  · have hlt : 1 < 2 ^ n := Nat.one_lt_two_pow hn0
    have hcop : Nat.Coprime 3 (2 ^ n) :=
      Nat.Coprime.pow_right n (by norm_num)
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hlt
    refine ⟨m, fun x => ?_⟩
    have hx : x ^ (2 ^ n) = 1 := by rw [← hn]; exact pow_card_eq_one'
    rw [← pow_mul, pow_eq_pow_mod (m * 3) hx, mul_comm m 3, hm, pow_one]

theorem exists_fixed_of_hom {W : Type} [CommGroup W] [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    [Nontrivial W] {Q : Type} [Group Q] (hQ : IsPGroup 2 Q) (ρ : Q →* MulAut W) :
    ∃ w : W, w ≠ 1 ∧ ∀ q : Q, ρ q w = w := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MulAction Q W := MulAction.compHom W ρ
  have hmod := hQ.card_modEq_card_fixedPoints W
  have hWp : IsPGroup 2 W := fun w => ⟨1, by simpa using hW w⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2) (G := W)).mp hWp
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h1 : Nat.card W = 1 := by simpa using hk
    have h2 := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial W)
    have h3 : 1 < Nat.card W := by simpa [Nat.card_eq_fintype_card] using h2
    omega
  have h2W : 2 ∣ Nat.card W := by
    rw [hk]
    exact dvd_pow_self 2 hk0
  have hdvd : 2 ∣ Nat.card (MulAction.fixedPoints Q W) :=
    (Nat.ModEq.dvd_iff hmod (dvd_refl 2)).mp h2W
  let x0 : MulAction.fixedPoints Q W := ⟨1, fun q => by show ρ q 1 = 1; exact map_one _⟩
  have hpos : 0 < Nat.card (MulAction.fixedPoints Q W) := by
    have : Nonempty (MulAction.fixedPoints Q W) := ⟨x0⟩
    exact Nat.card_pos
  have hgt : 1 < Nat.card (MulAction.fixedPoints Q W) := by
    obtain ⟨m, hm⟩ := hdvd
    omega
  have : Nontrivial (MulAction.fixedPoints Q W) := Finite.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨x, hx⟩ := exists_ne x0
  refine ⟨x.1, fun h => hx (Subtype.ext h), fun q => ?_⟩
  exact x.2 q

theorem exists_isPGroup_map_eq_of_surjective {H K : Type*} [Group H] [Group K] [Finite H] {q : ℕ}
    [Fact q.Prime] {f : H →* K} (hf : Function.Surjective f) {E : Subgroup K}
    (hE : IsPGroup q E) : ∃ P : Subgroup H, IsPGroup q P ∧ P.map f = E := by
  set W := E.comap f with hW
  let ψ : W →* E := (f.comp W.subtype).codRestrict E fun w => w.2
  have hψ : Function.Surjective ψ := by
    intro e
    obtain ⟨x, hx⟩ := hf e
    exact ⟨⟨x, show f x ∈ E by rw [hx]; exact e.2⟩, Subtype.ext hx⟩
  obtain ⟨T⟩ : Nonempty (Sylow q W) := inferInstance
  have htop : ((T.mapSurjective hψ : Sylow q E) : Subgroup E) = ⊤ :=
    ((T.mapSurjective hψ).maximal_isPGroup.eq_of_ge (hE.to_subgroup ⊤) le_top).symm
  rw [Sylow.coe_mapSurjective] at htop
  refine ⟨(T : Subgroup W).map W.subtype, T.isPGroup.map _, le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    exact w.2
  · intro e he
    have : (⟨e, he⟩ : E) ∈ (T : Subgroup W).map ψ := htop ▸ Subgroup.mem_top _
    obtain ⟨w, hw, hwe⟩ := this
    exact ⟨w, ⟨w, hw, rfl⟩, congrArg Subtype.val hwe⟩

theorem exists_isPGroup_map_mk_eq {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]
    (N : Subgroup H) [N.Normal] {Y : Subgroup (H ⧸ N)} (hY : IsPGroup p Y) :
    ∃ W : Subgroup H, IsPGroup p W ∧ W.map (QuotientGroup.mk' N) = Y := by
  set f := QuotientGroup.mk' N
  let g : Y.comap f →* Y := (f.comp (Y.comap f).subtype).codRestrict Y fun x => x.2
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨h, hy⟩, rfl⟩
  obtain ⟨S⟩ : Nonempty (Sylow p (Y.comap f)) := inferInstance
  have htop : (S : Subgroup (Y.comap f)).map g = ⊤ := by
    have h := (S.mapSurjective hg).maximal_isPGroup.eq_of_ge (hY.to_subgroup ⊤) le_top
    rw [Sylow.coe_mapSurjective] at h
    exact h.symm
  refine ⟨(S : Subgroup (Y.comap f)).map (Y.comap f).subtype, S.isPGroup.map _, ?_⟩
  have hcomp : f.comp (Y.comap f).subtype = Y.subtype.comp g := rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, htop, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

theorem exists_lift_pow_five {H W : Type*} [Group H] [Group W] (ψ : H →* W)
    (hk : IsPGroup 2 ψ.ker) (x : H) (hx : ψ x ^ 5 = 1) : ∃ t : H, ψ t = ψ x ∧ t ^ 5 = 1 := by
  have h5 : x ^ 5 ∈ ψ.ker := by rw [MonoidHom.mem_ker, map_pow, hx]
  obtain ⟨a, ha⟩ := hk ⟨x ^ 5, h5⟩
  have ha' : x ^ (5 * 2 ^ a) = 1 := by
    have := congrArg Subtype.val ha
    rw [Subgroup.coe_pow, Subgroup.coe_one] at this
    rw [pow_mul]
    exact this
  have h16 : 16 ^ a % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  refine ⟨x ^ (16 ^ a), ?_, ?_⟩
  · rw [map_pow, pow_eq_pow_mod _ hx, h16, pow_one]
  · rw [← pow_mul, show 16 ^ a * 5 = (5 * 2 ^ a) * 8 ^ a by
      rw [show (16 : ℕ) = 2 * 8 by norm_num, mul_pow]; ring, pow_mul, ha', one_pow]

open Subgroup in
theorem exists_mem_inf_center {G : Type*} [Group G] [Finite G] {P N : Subgroup G}
    (hP : IsPGroup 2 P) (hNP : N ≤ P) (hNn : ∀ g ∈ P, ∀ n ∈ N, g * n * g⁻¹ ∈ N) (hN : N ≠ ⊥) :
    ∃ y ∈ N, y ≠ 1 ∧ ∀ g ∈ P, g * y = y * g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  set N' := N.subgroupOf P with hN'
  have hN'n : N'.Normal := ⟨fun n hn g => by
    rw [hN', mem_subgroupOf] at hn ⊢
    exact hNn g g.2 n hn⟩
  have hN'ne : N' ≠ ⊥ := by
    intro h
    apply hN
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hNP hx⟩ : P) ∈ N' := hx
    rw [h, mem_bot] at this
    exact mem_bot.mpr (congrArg Subtype.val this)
  have := Group.IsNilpotent.inf_center_ne_bot_of_normal hN'ne
  obtain ⟨⟨y, hy⟩, hy1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp this
  obtain ⟨hyN, hyZ⟩ := mem_inf.mp hy
  refine ⟨(y : G), hyN, fun h => hy1 (Subtype.ext (Subtype.ext h)), fun g hg => ?_⟩
  have := mem_center_iff.mp hyZ ⟨g, hg⟩
  exact congrArg Subtype.val this

open scoped commutatorElement Pointwise in
open Subgroup in
set_option linter.unusedSectionVars false in
theorem exists_mem_normalizer_not_mem_of_pGroup {G : Type*} [Group G] [Finite G] {Q H : Subgroup G}
    (hQ : IsPGroup 2 Q) (hHQ : H ≤ Q) (hne : H ≠ Q) :
    ∃ q ∈ Q, q ∈ normalizer (H : Set G) ∧ q ∉ H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hlt : H.subgroupOf Q < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hne ?_
    apply le_antisymm hHQ
    intro q hq
    have : (⟨q, hq⟩ : Q) ∈ H.subgroupOf Q := by rw [htop]; trivial
    exact this
  have hnorm := Group.normalizerCondition_of_isNilpotent (H.subgroupOf Q) hlt
  obtain ⟨⟨q, hqQ⟩, hqN, hqH⟩ := _root_.exists_mem_notMem_of_lt hnorm
  refine ⟨q, hqQ, mem_normalizer_fintype fun x hx => ?_, fun hqH' => hqH hqH'⟩
  have hxQ : x ∈ Q := hHQ hx
  have hmem : (⟨x, hxQ⟩ : Q) ∈ H.subgroupOf Q := hx
  exact (mem_normalizer_iff.1 hqN ⟨x, hxQ⟩).1 hmem

open Subgroup in
theorem exists_mem_normalizer_of_lt' {G : Type*} [Group G] [Finite G] {P R : Subgroup G}
    (hR : IsPGroup 2 R) (hPR : P < R) : ∃ r ∈ R, r ∉ P ∧ r ∈ normalizer (P : Set G) := by
  have : Group.IsNilpotent R := hR.isNilpotent
  have hnc : NormalizerCondition R := Group.normalizerCondition_of_isNilpotent
  have hlt : P.subgroupOf R < ⊤ := by
    refine lt_of_le_of_ne le_top fun h => ?_
    have hRP : R ≤ P := fun r hr => by
      have : (⟨r, hr⟩ : R) ∈ P.subgroupOf R := by rw [h]; trivial
      exact this
    exact absurd hPR (not_lt_of_ge hRP)
  obtain ⟨⟨r, hrR⟩, hrN, hrP⟩ := Set.exists_of_ssubset (hnc _ hlt)
  refine ⟨r, hrR, hrP, ?_⟩
  have h2 : (⟨r, hrR⟩ : R) ∈ normalizer (P.subgroupOf R) := hrN
  rw [← Subgroup.subgroupOf_normalizer_eq hPR.le] at h2
  exact h2

open Subgroup in
theorem exists_mem_normalizer_of_not_le {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P Y : Subgroup G} (hP : IsPGroup p P) (hYP : Y ≤ P) (hne : ¬ P ≤ Y) :
    ∃ a ∈ P, a ∈ normalizer (Y : Set G) ∧ a ∉ Y := by
  set I := Y.subgroupOf P with hI
  have hIlt : I < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne fun x hx => ?_
    have : (⟨x, hx⟩ : P) ∈ I := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp this
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent (G := P) I hIlt
  obtain ⟨x, hxN, hxI⟩ := exists_mem_notMem_of_lt hlt
  have hxN' : (x : G) ∈ normalizer (Y : Set G) := by
    have : x ∈ (normalizer (Y : Set G)).subgroupOf P := by
      rw [subgroupOf_normalizer_eq hYP]
      exact hxN
    exact mem_subgroupOf.mp this
  exact ⟨x, x.2, hxN', fun hx => hxI (mem_subgroupOf.mpr hx)⟩

open Subgroup in
theorem exists_mem_normalizer_sub {G : Type*} [Group G] [Finite G] {S P : Subgroup G}
    (hP : IsPGroup 2 P) (hSP : S ≤ P) (hne : S ≠ P) :
    ∃ n ∈ P, n ∈ normalizer (S : Set G) ∧ n ∉ S := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt : S.subgroupOf P < ⊤ :=
    lt_top_iff_ne_top.2 fun h => hne (le_antisymm hSP (subgroupOf_eq_top.1 h))
  have hlt' := Group.normalizerCondition_of_isNilpotent _ hlt
  rw [← subgroupOf_normalizer_eq hSP] at hlt'
  obtain ⟨x, hx, hxS⟩ := exists_mem_notMem_of_lt hlt'
  exact ⟨x, x.2, mem_subgroupOf.1 hx, fun h => hxS (mem_subgroupOf.2 h)⟩

theorem exists_ne_one_mem_centralizer_of_normalizes {G : Type} [Group G] [Finite G]
    {S U : Subgroup G} (hS : IsPGroup 2 S) (hU : IsPGroup 2 U) (hU1 : U ≠ ⊥)
    (hSN : S ≤ Subgroup.normalizer (U : Set G)) :
    ∃ x ∈ U, x ≠ 1 ∧ ∀ s ∈ S, s * x = x * s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction S U :=
    { smul := fun s u => ⟨(s : G) * u * (s : G)⁻¹,
        (Subgroup.mem_normalizer_iff.mp (hSN s.2) (u : G)).mp u.2⟩
      one_smul := fun u => Subtype.ext
        (show ((1 : S) : G) * (u : G) * ((1 : S) : G)⁻¹ = u by simp)
      mul_smul := fun s t u => Subtype.ext
        (show ((s * t : S) : G) * (u : G) * ((s * t : S) : G)⁻¹ =
          (s : G) * ((t : G) * (u : G) * (t : G)⁻¹) * (s : G)⁻¹ by
          simp only [Subgroup.coe_mul, mul_inv_rev]; group) }
  let hact : MulAction S U := act
  have hnt : Nontrivial U := (U.nontrivial_iff_ne_bot).mpr hU1
  have hpU : 2 ∣ Nat.card U := by
    obtain ⟨n, hn0, hn⟩ := (hU.nontrivial_iff_card).mp hnt
    exact hn ▸ dvd_pow_self 2 (ne_of_gt hn0)
  have h1 : (1 : U) ∈ MulAction.fixedPoints S U := fun s =>
    Subtype.ext (by show (s : G) * 1 * (s : G)⁻¹ = 1; group)
  obtain ⟨b, hb, hb1⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hpU h1
  refine ⟨(b : G), b.2, fun h => hb1 (Subtype.ext h.symm), fun s hs => ?_⟩
  have hsb : (⟨s, hs⟩ : S) • b = b := hb ⟨s, hs⟩
  have h2 : (s : G) * (b : G) * (s : G)⁻¹ = (b : G) := congrArg Subtype.val hsb
  exact (mul_inv_eq_iff_eq_mul.mp h2)

theorem exists_orderOf_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} (hP : IsPGroup p ↥P) (hP1 : P ≠ ⊥) : ∃ y ∈ P, orderOf y = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : p ∣ Nat.card ↥P := by
    rcases hP.card_eq_or_dvd with h | h
    · exact absurd (Subgroup.eq_bot_of_card_eq P h) hP1
    · exact h
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hcard
  exact ⟨y, y.2, by rw [Subgroup.orderOf_coe]; exact hy⟩

theorem exists_orderOf_eq_two_of_isPGroup {G : Type} [Group G] [Finite G] {U : Subgroup G}
    (hU : IsPGroup 2 U) (hne : U ≠ ⊥) : ∃ z ∈ U, orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial U := (Subgroup.nontrivial_iff_ne_bot U).2 hne
  obtain ⟨n, hn, hcard⟩ := hU.nontrivial_iff_card.1 inferInstance
  have hdvd : 2 ∣ Nat.card U := by
    rw [hcard]
    exact dvd_pow_self 2 hn.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := U) 2 hdvd
  exact ⟨x, x.2, by rw [← hx, Subgroup.orderOf_coe]⟩

theorem exists_orderOf_two {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    [Nontrivial G] : ∃ g : G, orderOf g = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : Nat.card G ≠ 1 := Finite.one_lt_card.ne'
    exact this (by simpa using hn)
  exact exists_prime_orderOf_dvd_card' 2 (hn ▸ dvd_pow_self 2 hn0)

open Subgroup in
theorem exists_pgroup_lt_normalizer {G : Type*} [Group G] [Finite G] (p : ℕ)
    [Fact (Nat.Prime p)] (R Q : Subgroup G) (hQ : IsPGroup p Q) (hlt : R < Q) :
    ∃ E : Subgroup G, R < E ∧ IsPGroup p E ∧ E ≤ Q ⊓ normalizer (R : Set G) := by
  let W := R.subgroupOf Q
  let N := normalizer (W : Set Q)
  have hmap : W.map Q.subtype = R := Subgroup.map_subgroupOf_eq_of_le hlt.le
  have _ : Group.IsNilpotent Q := hQ.isNilpotent
  have hstrict : W < N := by
    apply lt_of_le_of_ne Subgroup.le_normalizer
    intro heq
    have htop : W = ⊤ :=
      normalizerCondition_iff_only_full_group_self_normalizing.mp
        Group.normalizerCondition_of_isNilpotent W heq.symm
    have hequal : R = Q := by
      apply le_antisymm hlt.le
      intro x hx
      have hW : (⟨x, hx⟩ : Q) ∈ W := by rw [htop]; trivial
      exact hW
    exact hlt.ne hequal
  refine ⟨N.map Q.subtype, ?_, (hQ.to_subgroup N).map Q.subtype, ?_⟩
  · rw [← hmap]
    exact Subgroup.map_subtype_lt_map_subtype.mpr hstrict
  · refine le_inf (Subgroup.map_subtype_le N) ?_
    have h := Subgroup.le_normalizer_map Q.subtype (H := W)
    rw [hmap] at h
    exact h

theorem exists_pow_eq_one_of_isPGroup_zpowers {H : Type*} [Group H] {g : H}
    (hg : IsPGroup 2 (Subgroup.zpowers g)) : ∃ n : ℕ, g ^ 2 ^ n = 1 := by
  obtain ⟨n, hn⟩ := hg ⟨g, Subgroup.mem_zpowers g⟩
  exact ⟨n, congrArg Subtype.val hn⟩

theorem exists_pow_orderOf_eq_two {P : Type*} [Group P] (hP : IsPGroup 2 P) {x : P} (hx : x ≠ 1) :
    ∃ n : ℕ, orderOf (x ^ n) = 2 := by
  obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp hP x
  cases j with
  | zero => exact absurd (orderOf_eq_one_iff.mp (by simpa using hj)) hx
  | succ j =>
    refine ⟨2 ^ j, ?_⟩
    rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero)
      (by rw [hj]; exact pow_dvd_pow 2 (Nat.le_succ j)), hj, pow_succ]
    simp

theorem false_of_isPGroup_two_of_pow_three {G : Type*} [Group G] {H : Subgroup G}
    (h : IsPGroup 2 H) {x : G} (hx : x ∈ H) (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1) : False := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 h ⟨x, hx⟩
  have hk' : orderOf x = 2 ^ k := by rwa [Subgroup.orderOf_mk] at hk
  have hdvd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
  rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h1 | h1
  · exact hx1 (orderOf_eq_one_iff.1 h1)
  · rw [h1] at hk'
    rcases k with _ | _ | k
    · simp at hk'
    · simp at hk'
    · have : 4 ∣ 2 ^ (k + 2) := ⟨2 ^ k, by ring⟩
      omega

theorem false_of_two_pow_eight_dvd {K : Type*} [Group K] [Finite K]
    (hP : ∀ P : Subgroup K, IsPGroup 2 P → Nat.card P ≤ 2 ^ 7) (hdvd : 2 ^ 8 ∣ Nat.card K) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP8⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
  have h := hP P (IsPGroup.of_card hP8)
  rw [hP8] at h
  norm_num at h

theorem ffRA_exists_conj_le {H : Type*} [Group H] [Finite H] {S : Subgroup H}
    (hSp : IsPGroup 2 S) (hSi : ¬ 2 ∣ S.index) {Q : Subgroup H} (hQ : IsPGroup 2 Q) :
    ∃ c : H, ∀ q ∈ Q, c * q * c⁻¹ ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := hQ.exists_le_sylow
  let SS : Sylow 2 H := hSp.toSylow hSi
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H SS P
  have hPeq : (P : Subgroup H) = S.map (MulAut.conj g).toMonoidHom := by
    have h1 : ((g • SS : Sylow 2 H) : Subgroup H) = (P : Subgroup H) := by rw [hg]
    rw [Sylow.coe_subgroup_smul, IsPGroup.toSylow_coe] at h1
    exact h1.symm
  refine ⟨g⁻¹, fun q hq => ?_⟩
  have hqP : q ∈ (P : Subgroup H) := hP hq
  rw [hPeq] at hqP
  obtain ⟨s, hs, rfl⟩ := hqP
  have e : g⁻¹ * (MulAut.conj g).toMonoidHom s * g⁻¹⁻¹ = s := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  rw [e]
  exact hs

theorem forall_mul_comm_of_forall_normal {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P)
    (h : ∀ B : Subgroup P, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      B ≤ Subgroup.center P) :
    ∀ a b : P, a * b = b * a := by
  classical
  set S : Set (Subgroup P) := {B | B.Normal ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a} with hS
  have hbot : (⊥ : Subgroup P) ∈ S := ⟨inferInstance, by simp⟩
  obtain ⟨B, ⟨hBn, hBc⟩, hBmax⟩ := (Set.toFinite S).exists_maximal ⟨⊥, hbot⟩
  have hBZ := h B hBn hBc
  have hBtop : B = ⊤ := by
    by_contra hBt
    have hQ : IsPGroup p (P ⧸ B) := hP.to_quotient B
    have : Nontrivial (P ⧸ B) := QuotientGroup.nontrivial_iff.mpr hBt
    have := hQ.center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center (P ⧸ B))
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (z : P ⧸ B)
    set C : Subgroup P := (Subgroup.zpowers (z : P ⧸ B)).comap (QuotientGroup.mk' B)
    have hzZ : Subgroup.zpowers (z : P ⧸ B) ≤ Subgroup.center (P ⧸ B) :=
      (Subgroup.zpowers_le).mpr z.2
    have hCn : C.Normal := (Subgroup.normal_of_le_center hzZ).comap _
    have hBC : B ≤ C := fun b hb => by
      change (QuotientGroup.mk' B b) ∈ Subgroup.zpowers (z : P ⧸ B)
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff b).mpr hb]
      exact Subgroup.one_mem _
    have hdecomp : ∀ a ∈ C, ∃ i : ℤ, ∃ β ∈ B, a = x ^ i * β := by
      intro a ha
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp ha
      refine ⟨i, (x ^ i)⁻¹ * a, ?_, by group⟩
      rw [← QuotientGroup.eq]
      change QuotientGroup.mk (x ^ i) = QuotientGroup.mk' B a
      rw [← hi, QuotientGroup.mk_zpow, hx]
    have hcen : ∀ β ∈ B, ∀ y : P, β * y = y * β := fun β hβ y =>
      (Subgroup.mem_center_iff.mp (hBZ hβ) y).symm
    have hCc : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := by
      intro a ha b hb
      obtain ⟨i, β, hβ, rfl⟩ := hdecomp a ha
      obtain ⟨j, γ, hγ, rfl⟩ := hdecomp b hb
      have hxx : x ^ i * x ^ j = x ^ j * x ^ i := (Commute.zpow_zpow_self x i j).eq
      calc x ^ i * β * (x ^ j * γ) = x ^ i * (β * x ^ j) * γ := by group
        _ = x ^ i * (x ^ j * β) * γ := by rw [hcen β hβ]
        _ = (x ^ i * x ^ j) * (β * γ) := by group
        _ = (x ^ j * x ^ i) * (γ * β) := by rw [hxx, hcen β hβ γ]
        _ = x ^ j * (x ^ i * γ) * β := by group
        _ = x ^ j * (γ * x ^ i) * β := by rw [hcen γ hγ]
        _ = x ^ j * γ * (x ^ i * β) := by group
    have hCB : C ≤ B := hBmax ⟨hCn, hCc⟩ hBC
    have hxC : x ∈ C := by
      change QuotientGroup.mk' B x ∈ Subgroup.zpowers (z : P ⧸ B)
      rw [QuotientGroup.mk'_apply, hx]
      exact Subgroup.mem_zpowers _
    apply hz
    apply Subtype.ext
    rw [← hx, Subgroup.coe_one, QuotientGroup.eq_one_iff]
    exact hCB hxC
  intro a b
  exact Subgroup.mem_center_iff.mp (hBZ (hBtop ▸ Subgroup.mem_top b)) a

theorem ggRCSS_not_isPGroup_two {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (h : q ∣ Nat.card G) : ¬ IsPGroup 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hP
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hP
  rw [hn] at h
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))

theorem ggRCS_inf_eq_bot_of_two {N : Type} [Group N] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A Q : Subgroup N} (hA : IsPGroup 2 A) (hQ : IsPGroup p Q) : A ⊓ Q = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxA, hxQ⟩
  rw [Subgroup.mem_bot]
  obtain ⟨k, hk⟩ := hA ⟨x, hxA⟩
  obtain ⟨m, hm⟩ := hQ ⟨x, hxQ⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hm' : x ^ p ^ m = 1 := by simpa using congrArg Subtype.val hm
  have hcop : Nat.Coprime (2 ^ k) (p ^ m) :=
    Nat.Coprime.pow k m ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have h1 : x ^ Nat.gcd (2 ^ k) (p ^ m) = 1 := pow_gcd_eq_one.mpr ⟨hk', hm'⟩
  rw [Nat.Coprime.gcd_eq_one hcop, pow_one] at h1
  exact h1

theorem hom_eq_one_of_odd_orderOf {H K : Type*} [Group H] [Group K] (hK : IsPGroup 2 K)
    (f : H →* K) (x : H) (hx : Odd (orderOf x)) : f x = 1 := by
  by_contra hne
  have h2 : 2 ∣ orderOf (f x) := hK.dvd_orderOf hne
  exact (Nat.not_even_iff_odd.mpr (hx.of_dvd_nat (orderOf_map_dvd f x)))
    (even_iff_two_dvd.mpr h2)

theorem i116e_exists_central {Γ : Type*} [Group Γ] [Finite Γ] {p : ℕ} [Fact p.Prime]
    {S T : Subgroup Γ} (hS : IsPGroup p ↥S) (hTS : T ≤ S)
    (hTn : S ≤ Subgroup.normalizer (T : Set Γ)) (hT : T ≠ ⊥) :
    ∃ z ∈ T, orderOf z = p ∧ ∀ s ∈ S, s * z = z * s := by
  have : (T.subgroupOf S).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hTS).2 hTn
  have : Group.IsNilpotent ↥S := hS.isNilpotent
  have hne : T.subgroupOf S ≠ ⊥ := by
    intro h
    apply hT
    rw [Subgroup.subgroupOf_eq_bot] at h
    rw [← inf_eq_left.2 hTS]
    exact disjoint_iff.1 h
  have h1 := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  have hp : IsPGroup p ↥(T.subgroupOf S ⊓ Subgroup.center ↥S) :=
    hS.to_subgroup (T.subgroupOf S ⊓ Subgroup.center ↥S)
  obtain ⟨w, hw⟩ : ∃ w : ↥(T.subgroupOf S ⊓ Subgroup.center ↥S), orderOf w = p := by
    have hnt : Nontrivial ↥(T.subgroupOf S ⊓ Subgroup.center ↥S) := Subgroup.nontrivial_iff_ne_bot _ |>.2 h1
    obtain ⟨k, hk⟩ := hp.exists_card_eq
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      exact (Finite.one_lt_card_iff_nontrivial.2 hnt).ne' hk
    exact exists_prime_orderOf_dvd_card' p (hk ▸ dvd_pow_self p hk0)
  refine ⟨((w : ↥S) : Γ), Subgroup.mem_subgroupOf.1 w.2.1, ?_, fun s hs => ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hw]
  · have := Subgroup.mem_center_iff.1 w.2.2 ⟨s, hs⟩
    exact congrArg Subtype.val this

theorem inf_eq_bot_of_pGroup_coprime {H : Type} [Group H] [Finite H]
    {A Y : Subgroup H} (hA : IsPGroup 3 A) (hY : Nat.Coprime 3 (Nat.card Y)) :
    A ⊓ Y = ⊥ := by
  have hK : IsPGroup 3 (A ⊓ Y : Subgroup H) := hA.to_le inf_le_left
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hK
  have hdvd : Nat.card (A ⊓ Y : Subgroup H) ∣ Nat.card Y :=
    Subgroup.card_dvd_of_le inf_le_right
  rw [hk] at hdvd
  have hcop : Nat.Coprime (3 ^ k) (Nat.card Y) := Nat.Coprime.pow_left k hY
  have h1 : 3 ^ k = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
  have hcard : Nat.card (A ⊓ Y : Subgroup H) = 1 := by
    rw [hk, h1]
  exact Subgroup.eq_bot_of_card_eq _ hcard

theorem injOn_of_odd_ker {M : Type} [Group M] [Finite M] {O : Subgroup M} [O.Normal]
    (hO : Odd (Nat.card O)) {Q : Subgroup M} (hQ : IsPGroup 2 Q) {a b : M} (ha : a ∈ Q)
    (hb : b ∈ Q) (hab : (QuotientGroup.mk' O) a = (QuotientGroup.mk' O) b) : a = b := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hab
  obtain ⟨k, hk⟩ := hQ ⟨a⁻¹ * b, mul_mem (inv_mem ha) hb⟩
  have h1 : orderOf (a⁻¹ * b) ∣ 2 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    have := congrArg Subtype.val hk
    simpa using this
  have h2 : orderOf (a⁻¹ * b) ∣ Nat.card O := Subgroup.orderOf_dvd_natCard O hab
  have h3 : orderOf (a⁻¹ * b) = 1 := by
    have h4 := Nat.dvd_gcd h1 h2
    have hcop : Nat.Coprime (2 ^ k) (Nat.card O) :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hO)
    rwa [hcop.gcd_eq_one, Nat.dvd_one] at h4
  rw [orderOf_eq_one_iff, inv_mul_eq_one] at h3
  exact h3

theorem isCyclic_of_pGroup_of_not_sq_dvd {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : ¬ p ^ 2 ∣ Nat.card G) {A : Subgroup G} (hA : IsPGroup p A) : IsCyclic A := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hA.exists_card_eq
  have hn1 : n ≤ 1 := by
    by_contra hlt
    apply h
    have h1 : p ^ 2 ∣ p ^ n := pow_dvd_pow p (by omega)
    exact h1.trans (hn ▸ A.card_subgroup_dvd_card)
  interval_cases n
  · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 (by simpa using hn)).1
    infer_instance
  · exact isCyclic_of_prime_card (by simpa using hn)

theorem isCyclic_of_unique_involution {P : Type*} [CommGroup P] [Finite P] (hP : IsPGroup 2 P)
    (h1 : ∀ a b : P, a ^ 2 = 1 → b ^ 2 = 1 → a ≠ 1 → b ≠ 1 → a = b) : IsCyclic P := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := P) (Monoid.ExponentExists.of_finite)
  by_contra hncyc
  have hne : Subgroup.zpowers g ≠ ⊤ := by
    intro htop
    exact hncyc ⟨g, fun x => by
      have hx : x ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top x
      exact hx⟩
  have hex : ∃ h : P, h ∉ Subgroup.zpowers g ∧ h ^ 2 ∈ Subgroup.zpowers g := by
    obtain ⟨y, hy⟩ : ∃ y : P, y ∉ Subgroup.zpowers g := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨e, he⟩ := hP y
    have hex' : ∃ k : ℕ, y ^ 2 ^ k ∈ Subgroup.zpowers g := ⟨e, by rw [he]; exact one_mem _⟩
    let k := Nat.find hex'
    have hk : y ^ 2 ^ k ∈ Subgroup.zpowers g := Nat.find_spec hex'
    have hk0 : k ≠ 0 := by
      intro h0
      have : y ^ 2 ^ k = y := by rw [h0, pow_zero, pow_one]
      exact hy (this ▸ hk)
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    refine ⟨y ^ 2 ^ k', fun hmem => ?_, ?_⟩
    · have := Nat.find_min hex' (show k' < k by omega)
      exact this hmem
    · rw [← pow_mul, ← pow_succ, show k' + 1 = k by omega]
      exact hk
  obtain ⟨h, hh, hh2⟩ := hex
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hh2
  obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp hP) g
  have hord_h : h ^ orderOf g = 1 := by
    rw [hg]
    exact Monoid.pow_exponent_eq_one h
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  ·
    rw [pow_zero] at hm
    rw [hm, pow_one] at hord_h
    exact hh (by rw [hord_h]; exact one_mem _)
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hgi : g ^ (i * (2 : ℤ) ^ m') = 1 := by
      have h3 : (h ^ 2) ^ 2 ^ m' = 1 := by
        rw [← pow_mul, show 2 * 2 ^ m' = 2 ^ (m' + 1) by ring, ← hm]
        exact hord_h
      rw [← hi, ← zpow_natCast, ← zpow_mul] at h3
      push_cast at h3
      exact h3
    have hdvd : ((2 ^ (m' + 1) : ℕ) : ℤ) ∣ i * (2 : ℤ) ^ m' := by
      rw [← hm]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hgi
    obtain ⟨j, hj⟩ : (2 : ℤ) ∣ i := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have h2 : (2 : ℤ) ^ m' ≠ 0 := pow_ne_zero _ (by norm_num)
      have : i * 2 ^ m' = (2 * c) * 2 ^ m' := by rw [hc]; push_cast; ring
      exact mul_right_cancel₀ h2 this
    set u := h * (g ^ j)⁻¹ with hu
    have hu2 : u ^ 2 = 1 := by
      rw [hu, mul_pow, inv_pow, ← zpow_natCast (g ^ j), ← zpow_mul, ← hi, hj]
      rw [show ((j : ℤ) * ((2 : ℕ) : ℤ)) = 2 * j by push_cast; ring]
      exact mul_inv_cancel _
    have hu1 : u ≠ 1 := by
      intro h1'
      apply hh
      have : h = g ^ j := by rw [hu] at h1'; exact (mul_inv_eq_one.mp h1')
      rw [this]
      exact Subgroup.zpow_mem_zpowers g j
    have hu_out : u ∉ Subgroup.zpowers g := by
      intro hmem
      apply hh
      have : h = u * g ^ j := by rw [hu]; group
      rw [this]
      exact mul_mem hmem (Subgroup.zpow_mem_zpowers g j)
    set v := g ^ 2 ^ m' with hv
    have hv2 : v ^ 2 = 1 := by
      rw [hv, ← pow_mul, show 2 ^ m' * 2 = 2 ^ (m' + 1) by ring, ← hm]
      exact pow_orderOf_eq_one g
    have hv1 : v ≠ 1 := by
      intro h1'
      have hdvd' := orderOf_dvd_of_pow_eq_one h1'
      rw [hm] at hdvd'
      have := Nat.le_of_dvd (by positivity) hdvd'
      have : 2 ^ (m' + 1) ≤ 2 ^ m' := this
      have h2 : 2 ^ m' < 2 ^ (m' + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have := h1 u v hu2 hv2 hu1 hv1
    exact hu_out (this ▸ Subgroup.npow_mem_zpowers g _)

theorem isMulCommutative_of_isPGroup_of_not_dvd_index {G : Type*} [Group G] [Finite G] {r : ℕ}
    [Fact r.Prime] (S : Subgroup G) [IsMulCommutative S] (hS : ¬ r ∣ S.index) {P : Subgroup G}
    (hP : IsPGroup r P) : IsMulCommutative P := by
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow r S))
  have hQ : ¬ r ∣ (Q.map S.subtype).index := by
    rw [Subgroup.index_map_subtype]
    exact Nat.Prime.not_dvd_mul Fact.out Q.not_dvd_index hS
  let R₀ : Sylow r G := (Q.isPGroup.map S.subtype).toSylow hQ
  have hR₀ : IsMulCommutative (R₀ : Subgroup G) :=
    isMulCommutative_anti (t := S) (Subgroup.map_subtype_le _)
  obtain ⟨R, hPR⟩ := hP.exists_le_sylow
  have hR : IsMulCommutative (R : Subgroup G) :=
    haveI := hR₀
    (R₀.equiv R).surjective.isMulCommutative
  exact isMulCommutative_anti hPR

theorem isPGroup_closure_dihedral {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (hab : (a * b) ^ 4 = 1) : IsPGroup 2 (Subgroup.closure {a, b}) := by
  set u : G := a * b with hu
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hau : a * u * a = u⁻¹ := by
    rw [hu, mul_inv_rev, hai, hbi]
    calc a * (a * b) * a = (a * a) * (b * a) := by group
      _ = b * a := by rw [ha, one_mul]
  have hconj : ∀ n : ℤ, a * u ^ n * a = u ^ (-n) := fun n => by
    have h1 : (a * u * a⁻¹) ^ n = a * u ^ n * a⁻¹ := conj_zpow
    rw [hai, hau, inv_zpow'] at h1
    exact h1.symm
  have hcomm : ∀ n : ℤ, a * u ^ n = u ^ (-n) * a := fun n => by
    calc a * u ^ n = a * u ^ n * (a * a) := by rw [ha, mul_one]
      _ = (a * u ^ n * a) * a := by group
      _ = u ^ (-n) * a := by rw [hconj n]
  have hu4 : u ^ 4 = 1 := hab
  let T : Subgroup G :=
    { carrier := {x | ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * a}
      mul_mem' := by
        rintro x y ⟨m, rfl | rfl⟩ ⟨n, rfl | rfl⟩
        · exact ⟨m + n, Or.inl (zpow_add u m n).symm⟩
        · exact ⟨m + n, Or.inr (by rw [zpow_add, mul_assoc])⟩
        · refine ⟨m + -n, Or.inr ?_⟩
          rw [zpow_add, mul_assoc, hcomm n, ← mul_assoc]
        · refine ⟨m + -n, Or.inl ?_⟩
          rw [zpow_add, mul_assoc, ← mul_assoc a, hconj n]
      one_mem' := ⟨0, Or.inl (zpow_zero u).symm⟩
      inv_mem' := by
        rintro x ⟨n, rfl | rfl⟩
        · exact ⟨-n, Or.inl (zpow_neg u n).symm⟩
        · refine ⟨n, Or.inr ?_⟩
          rw [mul_inv_rev, hai, ← zpow_neg, hcomm (-n), neg_neg] }
  have hle : Subgroup.closure ({a, b} : Set G) ≤ T := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [zpow_neg_one, hu, mul_inv_rev, hai, hbi, mul_assoc, ha, mul_one]
  intro g
  obtain ⟨n, hn | hn⟩ := hle g.2
  · refine ⟨2, ?_⟩
    apply Subtype.ext
    show (g : G) ^ 2 ^ 2 = 1
    have h4 : u ^ ((2 ^ 2 : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; simpa using hu4
    rw [hn, ← zpow_natCast, ← zpow_mul, zpow_mul', h4, one_zpow]
  · refine ⟨1, ?_⟩
    apply Subtype.ext
    show (g : G) ^ 2 ^ 1 = 1
    rw [hn, pow_one, pow_two]
    calc u ^ n * a * (u ^ n * a) = u ^ n * (a * u ^ n * a) := by group
      _ = 1 := by rw [hconj n, ← zpow_add]; simp

theorem isPGroup_closure_of_comm_gen {G : Type*} [Group G] {s : Set G}
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) (h4 : ∀ x ∈ s, x ^ 4 = 1) :
    IsPGroup 2 ↥(Subgroup.closure s) := by
  have h1 : Subgroup.closure s ≤ Subgroup.centralizer s := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact fun y hy => hcomm y hy x hx
  have h2 : Subgroup.closure s ≤ Subgroup.centralizer (Subgroup.closure s) := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    exact ((Subgroup.mem_centralizer_iff.mp (h1 hy)) x hx).symm
  have hc : ∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x :=
    fun x hx y hy => (Subgroup.mem_centralizer_iff.mp (h2 hy)) x hx
  have key : ∀ x ∈ Subgroup.closure s, x ^ 4 = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact h4 x hx
    | one => exact one_pow _
    | mul x y hx hy ihx ihy => rw [(Commute.mul_pow (hc x hx y hy) 4), ihx, ihy, one_mul]
    | inv x hx ihx => rw [inv_pow, ihx, inv_one]
  intro g
  exact ⟨2, Subtype.ext (by simpa using key g g.2)⟩

theorem isPGroup_closure_one_pair {Γ : Type*} [Group Γ] {p : ℕ} (hp : p.Prime) {Y : Γ}
    (hY : Y ^ p = 1) : IsPGroup p (Subgroup.closure ({1, Y} : Set Γ)) := by
  rw [Subgroup.closure_insert_one, ← Subgroup.zpowers_eq_closure]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hY) with h | h
  · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h, pow_zero])
  · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])

theorem isPGroup_closure_pair {X : Type} [Group X] {a b : X} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) : IsPGroup 2 (Subgroup.closure ({a, b} : Set X)) := by
  have hcomm : ∀ s ∈ ({a, b} : Set X), ∀ t ∈ ({a, b} : Set X), s * t = t * s := by
    intro s hs t ht
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · rfl
    · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hab
    · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact hab.symm
    · rw [Set.mem_singleton_iff] at hs ht; rw [hs, ht]
  have hsq : ∀ s ∈ ({a, b} : Set X), s * s = 1 := by
    intro s hs
    rcases hs with rfl | hs
    · exact ha
    · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact hb
  have hsub : ({a, b} : Set X) ⊆ Subgroup.centralizer ({a, b} : Set X) := by
    intro s hs
    exact Subgroup.mem_centralizer_iff.2 fun t ht => hcomm t ht s hs
  have hle : Subgroup.closure ({a, b} : Set X) ≤ Subgroup.centralizer ({a, b} : Set X) :=
    (Subgroup.closure_le _).2 hsub
  have hle' : Subgroup.closure ({a, b} : Set X) ≤
      Subgroup.centralizer (Subgroup.closure ({a, b} : Set X) : Set X) := by
    rw [Subgroup.centralizer_closure]
    exact hle
  have hcl : ∀ y ∈ Subgroup.closure ({a, b} : Set X), y * y = 1 := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact hsq y hy
    | one => simp
    | mul y z hy' hz' hy hz =>
      have hyz : z * y = y * z :=
        Subgroup.mem_centralizer_iff.1 (hle' hy') z hz'
      calc y * z * (y * z) = y * (z * y) * z := by group
        _ = y * (y * z) * z := by rw [hyz]
        _ = (y * y) * (z * z) := by group
        _ = 1 := by rw [hy, hz, one_mul]
    | inv y _ hy =>
      calc y⁻¹ * y⁻¹ = (y * y)⁻¹ := by group
        _ = 1 := by rw [hy, inv_one]
  intro g
  obtain ⟨g, hg⟩ := g
  refine ⟨1, Subtype.ext ?_⟩
  show g ^ (2 ^ 1) = 1
  rw [pow_one, sq]
  exact hcl g hg

theorem isPGroup_closure_pair_involutions {G : Type*} [Group G] {t s : G} (htt : t * t = 1)
    (hss : s * s = 1) {k : ℕ} (hk : (t * s) ^ 2 ^ k = 1) :
    IsPGroup 2 ↥(Subgroup.closure ({t, s} : Set G)) := by
  set r : G := t * s with hr
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
  have htr : t * r * t⁻¹ = r⁻¹ := by
    calc t * r * t⁻¹ = (t * t) * s * t := by rw [hr, hti]; group
      _ = s * t := by rw [htt]; group
      _ = r⁻¹ := by rw [hr, mul_inv_rev, hti, hsi]
  have hconj : ∀ i : ℤ, r ^ i * t = t * r ^ (-i) := by
    intro i
    have h1 : t * r ^ i * t = r ^ (-i) := by
      have : t * r ^ i * t⁻¹ = r ^ (-i) := by rw [← conj_zpow, htr, inv_zpow']
      rwa [hti] at this
    calc r ^ i * t = t * (t * r ^ i * t) := by
          rw [show t * (t * r ^ i * t) = (t * t) * r ^ i * t by group, htt]; group
      _ = t * r ^ (-i) := by rw [h1]
  have hmain : ∀ z ∈ Subgroup.closure ({t, s} : Set G), ∃ i : ℤ, z = r ^ i ∨ z = t * r ^ i := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨0, Or.inr (by simp)⟩
      · rw [Set.mem_singleton_iff] at hx
        refine ⟨1, Or.inr ?_⟩
        rw [hx, zpow_one, hr, ← mul_assoc, htt, one_mul]
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨i, hi | hi⟩ := hx <;> obtain ⟨j, hj | hj⟩ := hy
      · exact ⟨i + j, Or.inl (by rw [hi, hj, zpow_add])⟩
      · refine ⟨j - i, Or.inr ?_⟩
        rw [hi, hj, ← mul_assoc, hconj, mul_assoc, ← zpow_add, neg_add_eq_sub]
      · exact ⟨i + j, Or.inr (by rw [hi, hj, mul_assoc, ← zpow_add])⟩
      · refine ⟨j - i, Or.inl ?_⟩
        rw [hi, hj, mul_assoc, ← mul_assoc (r ^ i), hconj, mul_assoc t, ← mul_assoc t,
          ← mul_assoc (t * t), htt, one_mul, ← zpow_add, neg_add_eq_sub]
    | inv x _ hx =>
      obtain ⟨i, hi | hi⟩ := hx
      · exact ⟨-i, Or.inl (by rw [hi, zpow_neg])⟩
      · refine ⟨i, Or.inr ?_⟩
        rw [hi, mul_inv_rev, hti, ← zpow_neg, hconj, neg_neg]
  intro z
  obtain ⟨i, hi | hi⟩ := hmain z z.2
  · refine ⟨k, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  · refine ⟨1, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one, pow_one]
    rw [hi]
    calc (t * r ^ i) ^ 2 = t * (r ^ i * t) * r ^ i := by rw [pow_two]; group
      _ = (t * t) * r ^ (-i) * r ^ i := by rw [hconj]; group
      _ = 1 := by rw [htt, one_mul, ← zpow_add, neg_add_cancel, zpow_zero]

theorem isPGroup_ker_comp {A B C : Type*} [Group A] [Group B] [Group C] (f : B →* C)
    (e : A ≃* B) (h : IsPGroup 2 f.ker) : IsPGroup 2 (f.comp e.toMonoidHom).ker := by
  intro x
  obtain ⟨k, hk⟩ := h ⟨e x.1, x.2⟩
  have h1 : (e x.1) ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  refine ⟨k, Subtype.ext (e.injective ?_)⟩
  rw [Subgroup.coe_pow, map_pow, h1, OneMemClass.coe_one, map_one]

theorem isPGroup_ker_comp_equiv {A B C : Type*} [Group A] [Group B] [Group C] (ψ : A ≃* B)
    (f : B →* C) (hf : IsPGroup 2 f.ker) : IsPGroup 2 (f.comp ψ.toMonoidHom).ker := by
  intro x
  obtain ⟨k, hk⟩ := hf ⟨ψ x.1, x.2⟩
  refine ⟨k, Subtype.ext (ψ.injective ?_)⟩
  have h1 : (ψ x.1) ^ 2 ^ k = 1 := congrArg Subtype.val hk
  change ψ (x.1 ^ 2 ^ k) = ψ 1
  rw [map_pow, map_one]
  exact h1

theorem isPGroup_ker_of_injective {A B : Type*} [Group A] [Group B] (π : A →* B)
    (h : Function.Injective π) : IsPGroup 2 π.ker := by
  intro x
  refine ⟨0, ?_⟩
  have hx : (x : A) = 1 := h (by rw [map_one]; exact MonoidHom.mem_ker.mp x.2)
  apply Subtype.ext
  simpa using hx

theorem isPGroup_map_two {A B : Type*} [Group A] [Group B] {N : Subgroup A} (hN : IsPGroup 2 ↥N)
    (f : A →* B) : IsPGroup 2 ↥(N.map f) := by
  rintro ⟨_, ⟨n, hn, rfl⟩⟩
  obtain ⟨k, hk⟩ := hN ⟨n, hn⟩
  refine ⟨k, Subtype.ext ?_⟩
  have := congrArg (fun z : ↥N => f (z : A)) hk
  simpa [← map_pow] using this

theorem isPGroup_of_coprime_eq_one {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (h : ∀ g : G, Nat.Coprime p (orderOf g) → g = 1) : IsPGroup p G := by
  have := Fact.mk hp
  refine IsPGroup.iff_card.mpr ⟨(Nat.card G).primeFactorsList.length, ?_⟩
  refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqd => ?_
  by_contra hne
  have := Fact.mk hq
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqd
  have h1 : g = 1 := h g (by rw [hg]; exact (Nat.coprime_primes hp hq).mpr (Ne.symm hne))
  rw [h1, orderOf_one] at hg
  exact hq.one_lt.ne hg

theorem isPGroup_of_exp {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {E : Subgroup G}
    (hE : ∀ x ∈ E, x ^ p = 1) : IsPGroup p E := by
  have := Fact.mk hp
  rw [IsPGroup.iff_orderOf]
  intro g
  have hg : (g : G) ^ p = 1 := hE _ g.2
  have hd : orderOf (g : G) ∣ p := orderOf_dvd_of_pow_eq_one hg
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · exact ⟨0, by rw [pow_zero, ← Subgroup.orderOf_coe, h]⟩
  · exact ⟨1, by rw [pow_one, ← Subgroup.orderOf_coe, h]⟩

theorem isPGroup_of_le_of {G : Type} [Group G] {p : ℕ} {H K : Subgroup G} (hK : IsPGroup p K)
    (h : H ≤ K) : IsPGroup p H := by
  intro g
  obtain ⟨k, hk⟩ := hK ⟨g, h g.2⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  have := congrArg Subtype.val hk
  simpa using this

theorem isPGroup_of_pow_four {G : Type*} [Group G] {H : Subgroup G}
    (h : ∀ x ∈ H, x ^ 4 = 1) : IsPGroup 2 H :=
  fun x => ⟨2, Subtype.ext (h x.1 x.2)⟩

theorem isPGroup_prod {Q₁ Q₂ : Type} [Group Q₁] [Group Q₂] {A : Subgroup Q₁}
    {B : Subgroup Q₂} (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) : IsPGroup 2 ↥(A.prod B) := by
  rintro ⟨⟨a, b⟩, ha, hb⟩
  obtain ⟨i, hi⟩ := hA ⟨a, ha⟩
  obtain ⟨j, hj⟩ := hB ⟨b, hb⟩
  have hi' : a ^ 2 ^ i = 1 := congrArg Subtype.val hi
  have hj' : b ^ 2 ^ j = 1 := congrArg Subtype.val hj
  refine ⟨i + j, Subtype.ext (Prod.ext ?_ ?_)⟩
  · simp [pow_add, pow_mul, hi']
  · simp [pow_add, pow_mul', hj']

theorem isPGroup_quotient_of_sup {G : Type*} [Group G] {N T : Subgroup G} [N.Normal]
    (hT : IsPGroup 2 T) (hNT : N ⊔ T = ⊤) : IsPGroup 2 (G ⧸ N) := by
  have hT2' : IsPGroup 2 (T.map (QuotientGroup.mk' N)) := hT.map _
  have heq : T.map (QuotientGroup.mk' N) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hy : y ∈ N ⊔ T := by rw [hNT]; trivial
    rw [Subgroup.mem_sup_of_normal_left] at hy
    obtain ⟨n, hn, t, ht, rfl⟩ := hy
    refine ⟨t, ht, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have := (inferInstance : N.Normal).conj_mem _ hn t⁻¹
    simpa [mul_assoc] using this
  rw [heq] at hT2'
  exact hT2'.of_equiv Subgroup.topEquiv

open scoped commutatorElement in
theorem isPGroup_quotient_of_sup_eq_top {X : Type} [Group X] {Lx Tx : Subgroup X} [Lx.Normal]
    (hT : IsPGroup 2 Tx) (hLT : Lx ⊔ Tx = ⊤) : IsPGroup 2 (X ⧸ Lx) := by
  intro xb
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xb
  have hx : x ∈ Lx ⊔ Tx := hLT ▸ Subgroup.mem_top x
  rw [← SetLike.mem_coe, Subgroup.normal_mul] at hx
  obtain ⟨l, hl, t, ht, rfl⟩ := hx
  obtain ⟨k, hk⟩ := hT ⟨t, ht⟩
  refine ⟨k, ?_⟩
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff l).mpr hl, one_mul, ← QuotientGroup.mk_pow]
  have : t ^ 2 ^ k = 1 := congrArg Subtype.val hk
  rw [this]
  rfl

theorem isPGroup_subgroupOf' {G : Type*} [Group G] {P : Subgroup G} (L : Subgroup G)
    (hP : IsPGroup 2 P) : IsPGroup 2 (P.subgroupOf L) := by
  intro g
  obtain ⟨k, hk⟩ := hP ⟨((g.1 : ↥L) : G), Subgroup.mem_subgroupOf.mp g.2⟩
  have hk' : ((g.1 : ↥L) : G) ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  exact ⟨k, Subtype.ext (Subtype.ext hk')⟩

theorem isPGroup_subgroupOf_of {G : Type} [Group G] {p : ℕ} {H K : Subgroup G} (hK : IsPGroup p K) :
    IsPGroup p (K.subgroupOf H) := by
  intro x
  obtain ⟨k, hk⟩ := hK ⟨x.1.1, (Subgroup.mem_subgroupOf).1 x.2⟩
  refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
  have := congrArg (fun y : K => (y : G)) hk
  simpa using this

theorem isPGroup_three_of_pow {H : Type*} [Group H] (h : ∀ x : H, x ^ 3 = 1) : IsPGroup 3 H :=
  fun g => ⟨1, by simpa using h g⟩

theorem isPGroup_two_closure {H : Type*} [Group H] {S : Set H} (hsq : ∀ s ∈ S, s * s = 1)
    (hcomm : ∀ s ∈ S, ∀ s' ∈ S, s * s' = s' * s) : IsPGroup 2 (Subgroup.closure S) := by
  have hc1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    exact hcomm h hh s hs
  have hc2 : S ⊆ (Subgroup.centralizer ((Subgroup.closure S : Subgroup H) : Set H) : Set H) := by
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    exact (Subgroup.mem_centralizer_iff.mp (hc1 hh) s hs).symm
  have hc3 : Subgroup.closure S ≤
      Subgroup.centralizer ((Subgroup.closure S : Subgroup H) : Set H) :=
    (Subgroup.closure_le _).mpr hc2
  have hcomm' : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x :=
    fun x hx y hy => (Subgroup.mem_centralizer_iff.mp (hc3 hx) y hy).symm
  have hsq' : ∀ x ∈ Subgroup.closure S, x * x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hsq x hx
    | one => simp
    | mul x y hx hy ihx ihy =>
        have hxy : x * y = y * x := hcomm' x hx y hy
        calc x * y * (x * y) = x * (y * x) * y := by group
          _ = x * (x * y) * y := by rw [← hxy]
          _ = (x * x) * (y * y) := by group
          _ = 1 := by rw [ihx, ihy, one_mul]
    | inv x hx ihx =>
        have e : x⁻¹ * x⁻¹ = (x * x)⁻¹ := by group
        rw [e, ihx, inv_one]
  intro g
  refine ⟨1, ?_⟩
  rw [pow_one, pow_two]
  exact Subtype.ext (hsq' g.1 g.2)

theorem isPGroup_two_closure_dihedral {Q : Type} [Group Q] {u v : Q} (hu : u * u = 1) (hv : v * v = 1)
    (huv : (u * v) ^ 4 = 1) : IsPGroup 2 ↥(Subgroup.closure ({u, v} : Set Q)) := by
  set r : Q := u * v with hr
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hvi : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv
  have hur1 : u * r * u⁻¹ = r⁻¹ := by
    rw [hr, mul_inv_rev, hui, hvi]
    calc u * (u * v) * u = (u * u) * v * u := by group
      _ = v * u := by rw [hu, one_mul]
  have hur : ∀ k : ℤ, u * r ^ k * u = r ^ (-k) := by
    intro k
    have h2 : u * r ^ k * u⁻¹ = (u * r * u⁻¹) ^ k := by
      simp
    rw [hui] at h2 hur1
    rw [h2, hur1, inv_zpow, zpow_neg]
  have hur' : ∀ k : ℤ, u * r ^ k = r ^ (-k) * u := by
    intro k
    calc u * r ^ k = (u * r ^ k * u) * u := by rw [mul_assoc, mul_assoc, hu, mul_one]
      _ = r ^ (-k) * u := by rw [hur]
  let W : Subgroup Q :=
    { carrier := {g | ∃ k : ℤ, g = r ^ k ∨ g = r ^ k * u}
      one_mem' := ⟨0, Or.inl (by simp)⟩
      mul_mem' := by
        rintro a b ⟨ka, ha | ha⟩ ⟨kb, hb | hb⟩
        · exact ⟨ka + kb, Or.inl (by rw [ha, hb, zpow_add])⟩
        · exact ⟨ka + kb, Or.inr (by rw [ha, hb, zpow_add, mul_assoc])⟩
        · refine ⟨ka - kb, Or.inr ?_⟩
          rw [ha, hb, mul_assoc, hur', ← mul_assoc, ← zpow_add, sub_eq_add_neg]
        · refine ⟨ka - kb, Or.inl ?_⟩
          rw [ha, hb, mul_assoc, ← mul_assoc u, hur, ← zpow_add, sub_eq_add_neg]
      inv_mem' := by
        rintro a ⟨k, ha | ha⟩
        · exact ⟨-k, Or.inl (by rw [ha, zpow_neg])⟩
        · refine ⟨k, Or.inr ?_⟩
          rw [ha, mul_inv_rev, hui, ← zpow_neg, hur', neg_neg] }
  have hv' : v = r ^ (-1 : ℤ) * u := by
    have h1 : u * r = r ^ (-1 : ℤ) * u := by simpa using hur' 1
    calc v = u * r := by rw [hr, ← mul_assoc, hu, one_mul]
      _ = r ^ (-1 : ℤ) * u := h1
  have hD : Subgroup.closure ({u, v} : Set Q) ≤ W := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨0, Or.inr (by simp)⟩
    · exact ⟨-1, Or.inr hv'⟩
  intro x
  obtain ⟨k, hk | hk⟩ := hD x.2
  · refine ⟨2, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, hk]
    norm_num
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, huv, one_zpow]
  · refine ⟨2, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, hk]
    have h2 : (r ^ k * u) ^ 2 = 1 := by
      rw [sq, mul_assoc, ← mul_assoc u, hur, ← zpow_add, add_neg_cancel, zpow_zero]
    norm_num
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, one_pow]

theorem isPGroup_two_closure_of_comm {B : Type*} [Group B] (S : Set B) (h2 : ∀ x ∈ S, x * x = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) : IsPGroup 2 (Subgroup.closure S) := by
  have hSC : S ⊆ (Subgroup.centralizer S : Set B) := by
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact fun h hh => hc h hh x hx
  have hcl : Subgroup.closure S ≤ Subgroup.centralizer S := (Subgroup.closure_le _).mpr hSC
  have hcomm : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
    intro x hx y hy
    have hx' := Subgroup.closure_le_centralizer_centralizer S hx
    rw [Subgroup.mem_centralizer_iff] at hx'
    exact (hx' y (hcl hy)).symm
  have hsq : ∀ x ∈ Subgroup.closure S, x * x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact h2 x hx
    | one => simp
    | mul x y hx hy ihx ihy =>
      have hyx : Commute y x := (hcomm x hx y hy).symm
      calc (x * y) * (x * y) = (x * x) * (y * y) := hyx.mul_mul_mul_comm x y
        _ = 1 := by rw [ihx, ihy, mul_one]
    | inv x _ ih => rw [← mul_inv_rev, ih, inv_one]
  intro g
  refine ⟨1, Subtype.ext ?_⟩
  have hg := hsq (g : B) g.2
  simpa [pow_two] using hg

theorem isPGroup_two_closure_pair {Q : Type*} [Group Q] {a b : Q} (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b = b * a) :
    IsPGroup 2 (Subgroup.closure ({a, b} : Set Q)) := by
  have hSc : ∀ u ∈ ({a, b} : Set Q), ∀ v ∈ ({a, b} : Set Q), u * v = v * u := by
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact hab
    · exact hab.symm
    · rfl
  have hpair : ({a, b} : Set Q).Pairwise Commute := fun u hu v hv _ => hSc u hu v hv
  have hcomm : ∀ u ∈ Subgroup.closure ({a, b} : Set Q), ∀ v ∈ Subgroup.closure ({a, b} : Set Q),
      u * v = v * u := by
    intro u hu v hv
    exact congrArg Subtype.val
      ((Subgroup.isMulCommutative_closure hpair).is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
  have hsq : ∀ w ∈ Subgroup.closure ({a, b} : Set Q), w * w = 1 := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    | one => exact one_mul 1
    | mul x y hx hy hxe hye =>
      calc x * y * (x * y) = x * (y * x) * y := by group
        _ = x * (x * y) * y := by rw [hcomm y hy x hx]
        _ = (x * x) * (y * y) := by group
        _ = 1 := by rw [hxe, hye, one_mul]
    | inv x _ hxe =>
      calc x⁻¹ * x⁻¹ = (x * x)⁻¹ := by group
        _ = 1 := by rw [hxe, inv_one]
  intro w
  exact ⟨1, Subtype.ext (by simpa [pow_two] using hsq w w.2)⟩

theorem isPGroup_two_of_forall_sq {G : Type*} [Group G] (H : Subgroup G)
    (h : ∀ x ∈ H, x * x = 1) : IsPGroup 2 H :=
  fun x => ⟨1, Subtype.ext (by simpa [pow_two] using h x.1 x.2)⟩

theorem isPGroup_two_of_odd {X : Type*} [Group X] [Finite X]
    (h : ∀ x : X, Odd (orderOf x) → x = 1) : IsPGroup 2 X := by
  intro x
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  refine ⟨k, h _ ?_⟩
  have : orderOf (x ^ 2 ^ k) = m := by
    rw [orderOf_pow' x (pow_ne_zero k two_ne_zero), hkm,
      Nat.gcd_eq_right (Dvd.intro m rfl), Nat.mul_div_cancel_left _ (pow_pos two_pos k)]
  rw [this]
  exact hm

theorem isPGroup_two_sup_of_comm {G : Type} [Group G] {A B : Subgroup G}
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hA : IsPGroup 2 ↥A) (hB : IsPGroup 2 ↥B) :
    IsPGroup 2 ↥(A ⊔ B) :=
  hA.to_sup_of_normal_right' hB fun a ha =>
    Subgroup.centralizer_le_normalizer _
      (Subgroup.mem_centralizer_iff.mpr fun b hb => (hc a ha b hb).symm)

theorem isPGroup_two_zpowers_of_sq {H : Type} [Group H] [Finite H] {x : H} (hx : x * x = 1) :
    IsPGroup 2 (Subgroup.zpowers x) := by
  have hord : orderOf x ∣ 2 ^ 1 :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_one, pow_two]; exact hx)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord
  exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])

theorem isPGroup_zpowers_four {L : Type*} [Group L] {p : ℕ} {a : L} (ha : a ^ p = 1) :
    IsPGroup p (Subgroup.zpowers a) :=
  IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one ha)

theorem isPGroup_zpowers_iff {X : Type} [Group X] (x : X) :
    IsPGroup 2 (Subgroup.zpowers x) ↔ ∃ n : ℕ, x ^ (2 ^ n) = 1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h ⟨x, Subgroup.mem_zpowers x⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : orderOf x ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])

theorem isPGroup_zpowers_of_pow_eq_one_of_prime {G : Type*} [Group G] {r : ℕ}
    (hr : r.Prime) {σ : G} (hσ : σ ^ r = 1) : IsPGroup r (Subgroup.zpowers σ) := by
  rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hσ) with h | h
  · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h, pow_zero])
  · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])

theorem isPGroup_zpowers_of_pow_four {G : Type*} [Group G] {g : G} (h : g ^ 4 = 1) :
    IsPGroup 2 (Subgroup.zpowers g) := by
  have hd : orderOf g ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hi])

theorem isPGroup_zpowers_of_pow_pow_eq_one {G : Type*} [Group G] {p k : ℕ} {y : G} (hy : y ^ p ^ k = 1) :
    IsPGroup p (Subgroup.zpowers y) := by
  intro g
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
  refine ⟨k, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, ← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy,
    one_zpow, Subgroup.coe_one]

theorem isPGroup_zpowers_of_pow_prime {Q : Type} [Group Q] {p : ℕ} (_hp : p.Prime) {a : Q}
    (ha : a ^ p = 1) : IsPGroup p (Subgroup.zpowers a) := by
  intro g
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
  refine ⟨1, Subtype.ext ?_⟩
  have h1 : (a ^ n) ^ p = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, one_zpow]
  rw [pow_one, Subgroup.coe_pow, ← hn]
  simpa using h1

theorem isPGroup_zpowers_of_sq_sq {H : Type} [Group H] {e : H} (h : e * e * (e * e) = 1) :
    IsPGroup 2 ↥(Subgroup.zpowers e) := by
  have h4 : e ^ 2 ^ 2 = 1 := by
    rw [show (2 : ℕ) ^ 2 = 2 + 2 from rfl, pow_add, sq, h]
  have hd : orderOf e ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h4
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])

theorem isPGroup_zpowers_uc6b {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {g : G} {a : ℕ}
    (h : g ^ p ^ a = 1) : IsPGroup p (Subgroup.zpowers g) := by
  have hd : orderOf g ∣ p ^ a := orderOf_dvd_of_pow_eq_one h
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact IsPGroup.of_card (n := b) (by rw [Nat.card_zpowers, hb])

theorem ksm_isPGroup_zpowers {X : Type} [Group X] [Finite X] {z : X} {k : ℕ}
    (hz : z ^ 2 ^ k = 1) : IsPGroup 2 (Subgroup.zpowers z) :=
  IsPGroup.of_card_dvd_pow (n := k) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hz)

theorem l114f_isPGroup_zpowers {Y : Type} [Group Y] {p : ℕ} [_hp : Fact p.Prime] {g : Y}
    (hg : g ^ p = 1) : IsPGroup p ↥(Subgroup.zpowers g) := by
  intro x
  refine ⟨1, Subtype.ext ?_⟩
  have hx : (x : Y) ^ p = 1 := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 x.2
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]
  simpa [pow_one] using hx

theorem lbi_isPGroup_of_exp {G : Type} [Group G] (K : Subgroup G) (h3 : ∀ w ∈ K, w ^ 3 = 1) :
    IsPGroup 3 K := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [IsPGroup.iff_orderOf]
  intro g
  have hg : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one (Subtype.ext (h3 g g.2))
  rcases (Nat.dvd_prime Nat.prime_three).1 hg with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

theorem le_isPGroup_map {H K : Type} [Group H] [Group K] (f : H →* K) {P : Subgroup H}
    (hP : IsPGroup 2 P) : IsPGroup 2 (P.map f) := by
  intro g
  obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.1 g.2
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  refine ⟨k, Subtype.ext ?_⟩
  have h1 : x ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have h2 : (g : K) = f x := hxg.symm
  rw [Subgroup.coe_pow, Subgroup.coe_one, h2, ← map_pow, h1, map_one]

theorem le_of_isPGroup_of_odd_index {H : Type*} [Group H] [Finite H] {M : Subgroup H} [M.Normal]
    (hM : Odd M.index) {A : Subgroup H} (hA : IsPGroup 2 A) : A ≤ M := by
  intro a ha
  obtain ⟨k, hk⟩ := hA ⟨a, ha⟩
  have h0 : a ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have h1 : (QuotientGroup.mk a : H ⧸ M) ^ 2 ^ k = 1 := by
    rw [← QuotientGroup.mk_pow, h0, QuotientGroup.mk_one]
  have h2 : orderOf (QuotientGroup.mk a : H ⧸ M) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h1
  have h3 : orderOf (QuotientGroup.mk a : H ⧸ M) ∣ M.index := orderOf_dvd_natCard _
  have h4 : Nat.Coprime (2 ^ k) M.index := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hM)
  have h5 := (Nat.Coprime.coprime_dvd_left h2 h4).eq_one_of_dvd h3
  rw [orderOf_eq_one_iff] at h5
  exact (QuotientGroup.eq_one_iff a).mp h5

theorem lt_inf_normalizer_of_lt' {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {Y W : Subgroup G} (hW : IsPGroup p ↥W) (hYW : Y < W) :
    Y < W ⊓ Subgroup.normalizer (Y : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent ↥W := hW.isNilpotent
  have hle : Y ≤ W := hYW.le
  have hlt : Y.subgroupOf W < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    rw [Subgroup.subgroupOf_eq_top] at h
    exact absurd hYW (not_lt_of_ge h)
  have h2 := Group.normalizerCondition_of_isNilpotent (G := ↥W) (Y.subgroupOf W) hlt
  rw [← Subgroup.subgroupOf_normalizer_eq hle] at h2
  obtain ⟨x, hx1, hx2⟩ := (lt_iff_le_and_exists_mem_notMem.mp h2).2
  refine lt_of_le_of_ne (le_inf hle Subgroup.le_normalizer) ?_
  intro heq
  apply hx2
  have hxm : (x : G) ∈ W ⊓ Subgroup.normalizer (Y : Set G) := ⟨x.2, hx1⟩
  rw [← heq] at hxm
  exact hxm

open Subgroup in
theorem normal_isPGroup_perm_three_eq_bot (N : Subgroup (Equiv.Perm (Fin 3))) [N.Normal]
    (hN : IsPGroup 2 N) : N = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  by_contra hne
  have hx1 : x ≠ 1 := fun h => hne (by rw [h]; exact Subgroup.one_mem _)
  have key : ∀ y : Equiv.Perm (Fin 3), y ≠ 1 → ∃ σ : Equiv.Perm (Fin 3),
      y * (σ * y * σ⁻¹) ≠ 1 ∧ (y * (σ * y * σ⁻¹)) ^ 3 = 1 := by decide +kernel
  obtain ⟨σ, h1, h3⟩ := key x hx1
  have hw : x * (σ * x * σ⁻¹) ∈ N := Subgroup.mul_mem _ hx (Normal.conj_mem x hx σ)
  obtain ⟨k, hk⟩ := hN ⟨_, hw⟩
  have hk' : (x * (σ * x * σ⁻¹)) ^ (2 ^ k) = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have hdvd : orderOf (x * (σ * x * σ⁻¹)) ∣ Nat.gcd 3 (2 ^ k) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one hk')
  have hcop : Nat.gcd 3 (2 ^ k) = 1 :=
    Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 3 2)
  rw [hcop] at hdvd
  exact h1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 hdvd))

theorem normal_pGroup_eq_bot_of_simple {X : Type} [Group X] [Finite X] (hs : IsSimpleGroup X)
    (hnc : ∃ a b : X, a * b ≠ b * a) {p : ℕ} [Fact p.Prime] (N : Subgroup X) [N.Normal]
    (hN : IsPGroup p N) : N = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exact h
  · exfalso
    rw [h] at hN
    have hX : IsPGroup p X := hN.of_equiv Subgroup.topEquiv
    obtain ⟨a, b, hab⟩ := hnc
    have : Nontrivial X := ⟨⟨a, b, fun h => hab (by rw [h])⟩⟩
    have : Nontrivial (Subgroup.center X) := hX.center_nontrivial
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h2 | h2
    · obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : Subgroup.center X)
      rw [h2, Subgroup.mem_bot] at hx
      exact hx1 (Subtype.ext hx)
    · have : a ∈ Subgroup.center X := by rw [h2]; exact Subgroup.mem_top a
      exact hab ((Subgroup.mem_center_iff.mp this b).symm)

theorem not_isPGroup_of_isSimpleGroup {X : Type*} [Group X] [Finite X] [IsSimpleGroup X]
    (hnab : ∃ a b : X, a * b ≠ b * a) {p : ℕ} [Fact p.Prime] : ¬ IsPGroup p X := by
  intro hp
  have : Group.IsNilpotent X := hp.isNilpotent
  obtain ⟨a, b, hab⟩ := hnab
  exact hab ((IsSimpleGroup.comm_iff_isSolvable.2 inferInstance) a b)

open Subgroup in
theorem not_isPGroup_of_simple {G : Type} [Group G] [Finite G] (hs : IsSimpleGroup G)
    (hna : ∃ a b : G, a * b ≠ b * a) : ¬ IsPGroup 2 G := by
  intro h2
  have := hs
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, b, hab⟩ := hna
  have hZ := h2.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h3 | h3
  · rw [h3] at hZ
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hZ
    rw [Subgroup.mem_bot] at hx hy
    exact hxy (Subtype.ext (hx.trans hy.symm))
  · have : a ∈ center G := by rw [h3]; exact Subgroup.mem_top _
    exact hab ((Subgroup.mem_center_iff.1 this b).symm)

open Subgroup in
theorem not_isPGroup_of_simple_nonabelian {T : Type*} [Group T] [Finite T] (hs : IsSimpleGroup T)
    (hna : ∃ a b : T, a * b ≠ b * a) : ¬ IsPGroup 2 T := by
  intro hP
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial T := hs.toNontrivial
  have hc := hP.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T) with h | h
  · rw [h] at hc
    exact (Subgroup.nontrivial_iff_ne_bot _).mp hc rfl
  · obtain ⟨a, b, hab⟩ := hna
    have hb : b ∈ center T := h ▸ mem_top b
    exact hab (mem_center_iff.1 hb a)

theorem not_isPGroup_of_three_dvd {K : Type*} [Group K] [Finite K]
    (h3 : 3 ∣ Nat.card K) : ¬ IsPGroup 2 K := by
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h2
  rw [hn] at h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
    (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

theorem not_isPGroup_three_of_card_sixty {Y : Type*} [Group Y] [Finite Y] (K : Subgroup Y)
    (h : Nat.card K = 60) : ¬ IsPGroup 3 K := by
  intro hK
  obtain ⟨n, hn⟩ := hK.exists_card_eq
  rw [h] at hn
  have h5 : 5 ∣ 3 ^ n := hn ▸ (by norm_num : 5 ∣ 60)
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
  omega

theorem not_mem_of_orderOf_eq_three {G : Type*} [Group G] {R : Subgroup G} (h2 : IsPGroup 2 R)
    {c : G} (hc : orderOf c = 3) : c ∉ R := by
  intro hcR
  obtain ⟨k, hk⟩ := h2 ⟨c, hcR⟩
  have hk' : c ^ (2 ^ k) = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have hdvd := orderOf_dvd_of_pow_eq_one hk'
  rw [hc] at hdvd
  have h3 : (3 : ℕ) ∣ 2 := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd)
  omega

theorem not_pGroup_of_pow {M : Type*} [Group M] {G N : Subgroup M} {p k : ℕ} [Fact p.Prime]
    (hk : ¬ p ^ (k + 1) ∣ Nat.card G) (hN : IsPGroup p ↥N) {z : M} (hzN : z ∈ N) (hzG : z ∈ G)
    (hz : z ^ (p ^ k) ≠ 1) : False := by
  obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp hN) ⟨z, hzN⟩
  have hj' : orderOf z = p ^ j := by rwa [Subgroup.orderOf_mk] at hj
  have hdvd : orderOf z ∣ Nat.card G := by
    have := orderOf_dvd_natCard (⟨z, hzG⟩ : ↥G)
    rwa [Subgroup.orderOf_mk] at this
  rw [hj'] at hdvd
  have hjk : j ≤ k := by
    by_contra hlt
    exact hk ((pow_dvd_pow p (by omega : k + 1 ≤ j)).trans hdvd)
  apply hz
  rw [← orderOf_dvd_iff_pow_eq_one, hj']
  exact pow_dvd_pow p hjk

theorem not_three_dvd_of_isPGroup_two {X : Type*} [Group X] [Finite X] {K : Subgroup X}
    (hK : IsPGroup 2 K) : ¬ 3 ∣ Nat.card K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK
  rw [hk]
  intro h
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h) (by norm_num)

theorem not_two_dvd_card_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) : ¬ 2 ∣ Nat.card G := by
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  rw [hk]
  intro h
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : p.Prime)).mp
    (Nat.prime_two.dvd_of_dvd_pow h)
  exact hp2 h2.symm

theorem odd_orderOf_of_isPGroup_five {G : Type} [Group G] {Y : Subgroup G} (hY : IsPGroup 5 Y) :
    ∀ y ∈ Y, Odd (orderOf y) := by
  intro y hy
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hY) ⟨y, hy⟩
  have h1 : orderOf y = 5 ^ k := by
    rw [← Subgroup.orderOf_coe (⟨y, hy⟩ : ↥Y)] at hk
    exact hk
  rw [h1]
  exact Odd.pow (by decide)

theorem odd_orderOf_of_mem_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {H : Subgroup G} (hH : IsPGroup p H) {α : G} (hα : α ∈ H) : Odd (orderOf α) := by
  obtain ⟨k, hk⟩ := hH ⟨α, hα⟩
  have hk' : α ^ p ^ k = 1 := congrArg Subtype.val hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hk')
  rw [hj]
  exact (hp.odd_of_ne_two hp2).pow

theorem orderOf_eq_two_pow_of_isPGroup {D : Type} [Group D] {W : Subgroup D} (hW : IsPGroup 2 ↥W)
    {w : D} (hw : w ∈ W) : ∃ k : ℕ, orderOf w = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hW) ⟨w, hw⟩
  rw [Subgroup.orderOf_mk] at hk
  exact ⟨k, hk⟩

theorem orderOf_two_pow_of_mem {Gt : Type*} [Group Gt] {Tb : Subgroup Gt}
    (hT2 : IsPGroup 2 Tb) {t : Gt} (ht : t ∈ Tb) : ∃ k : ℕ, orderOf t = 2 ^ k := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hT2 ⟨t, ht⟩
  refine ⟨k, ?_⟩
  have : orderOf (⟨t, ht⟩ : ↥Tb) = 2 ^ k := by simpa using hk
  rwa [Subgroup.orderOf_mk] at this

theorem ot_pow_two_eq_one_of_isPGroup {Y : Type*} [Group Y] (V : Subgroup Y)
    (hV : IsPGroup 2 V) {α : Y} (hα : α ∈ V) : ∃ k : ℕ, α ^ (2 ^ k) = 1 := by
  obtain ⟨k, hk⟩ := hV ⟨α, hα⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

open scoped commutatorElement in
theorem pGroup_of_pKernel_pRange
    {source : Type u} {target : Type v} [Group source] [Group target]
    (prime : ℕ) (hom : source →* target)
    (hkernel : IsPGroup prime hom.ker) (hrange : IsPGroup prime hom.range) :
    IsPGroup prime source := by
  have hkernelRestrict : IsPGroup prime hom.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact hkernel
  have htop : IsPGroup prime (⊤ : Subgroup source) := by
    have hgroup := (hrange.to_subgroup ⊤).comap_of_ker_isPGroup hom.rangeRestrict hkernelRestrict
    rw [Subgroup.comap_top] at hgroup
    exact hgroup
  exact htop.of_equiv Subgroup.topEquiv

lemma p_group_normalizer_condition {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P) {H : Subgroup P} (hH : H < ⊤) :
    H < Subgroup.normalizer (H : Set P) := by
  classical
  have htop : IsPGroup p (⊤ : Subgroup P) :=
    IsPGroup.of_equiv (hG := hP) (Subgroup.topEquiv (G := P)).symm
  have hHp : IsPGroup p H := htop.to_le hH.le
  have hmod : Nat.card (P ⧸ H) ≡ Nat.card (MulAction.fixedPoints (↥H) (P ⧸ H)) [MOD p] :=
    hHp.card_modEq_card_fixedPoints (α := P ⧸ H)
  have htotal : p ∣ Nat.card (P ⧸ H) := by
    rw [← Subgroup.index_eq_card]
    have hindex_ne_one : H.index ≠ 1 := by
      intro h1
      exact hH.ne' (Subgroup.index_eq_one.mp h1).symm
    rcases (hP.index H) with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      intro hk0
      apply hindex_ne_one
      simp [hk, hk0]
    rw [hk]
    exact dvd_pow_self p hk0
  have hfixed : p ∣ Nat.card (MulAction.fixedPoints (↥H) (P ⧸ H)) :=
    Nat.modEq_zero_iff_dvd.mp ((hmod.symm).trans htotal.modEq_zero_nat)
  have hfixed_card : Nat.card (MulAction.fixedPoints (↥H) (P ⧸ H)) =
      (H.comap (Subgroup.normalizer (H : Set P)).subtype).index := by
    calc
      Nat.card (MulAction.fixedPoints (↥H) (P ⧸ H)) =
          Nat.card (Subgroup.normalizer (H : Set P) ⧸
            H.comap (Subgroup.normalizer (H : Set P)).subtype) := by
            exact Nat.card_congr
              (Sylow.fixedPointsMulLeftCosetsEquivQuotient (H := H))
      _ = (H.comap (Subgroup.normalizer (H : Set P)).subtype).index := by
            rw [Subgroup.index_eq_card]
  have hfixed' : p ∣ (H.subgroupOf (Subgroup.normalizer (H : Set P))).index := by
    simpa [hfixed_card, Subgroup.comap_subtype] using hfixed
  have hindex_ne_one : (H.subgroupOf (Subgroup.normalizer (H : Set P))).index ≠ 1 := by
    intro h1
    have : p ∣ (1 : ℕ) := by
      simpa [h1] using hfixed'
    exact (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) this
  refine lt_of_le_of_ne H.le_normalizer ?_
  intro heq
  apply hindex_ne_one
  rw [← heq]
  rw [Subgroup.subgroupOf_self]
  exact Subgroup.index_top

theorem pgroup_elt {N : Type} [Group N] {q : ℕ} {a : Subgroup N}
    (ha : IsPGroup q a) {x : N} (hx : x ∈ a) : ∃ k : ℕ, x ^ q ^ k = 1 := by
  obtain ⟨k, hk⟩ := ha ⟨x, hx⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

theorem pmb_mul_card_le_of_lt {G : Type*} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    (hG : IsPGroup r G) {K L : Subgroup G} (hKL : K < L) :
    r * Nat.card K ≤ Nat.card L := by
  have hLp : IsPGroup r L := hG.to_subgroup L
  have hne : K.subgroupOf L ≠ ⊤ := fun htop =>
    (ne_of_lt hKL) (le_antisymm hKL.le (Subgroup.subgroupOf_eq_top.mp htop))
  obtain ⟨n, hn⟩ := hLp.index (K.subgroupOf L)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (Subgroup.index_eq_one.mp (by rw [hn, pow_zero]))
  have hdvd : r ∣ (K.subgroupOf L).index := by
    rw [hn]
    exact dvd_pow_self r hn0
  have hpos : 0 < (K.subgroupOf L).index := by
    rw [hn]
    exact pow_pos (Fact.out : r.Prime).pos n
  have hle : r ≤ (K.subgroupOf L).index := Nat.le_of_dvd hpos hdvd
  have hKc : Nat.card (K.subgroupOf L) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL.le).toEquiv
  have hm := Subgroup.card_mul_index (K.subgroupOf L)
  rw [hKc] at hm
  calc r * Nat.card K ≤ (K.subgroupOf L).index * Nat.card K := Nat.mul_le_mul_right _ hle
    _ = Nat.card L := by rw [mul_comm]; exact hm

open Equiv Equiv.Perm in
theorem pow_sixteen {R : Subgroup (Perm (Fin 7))} (h2 : IsPGroup 2 R) {g : Perm (Fin 7)}
    (hg : g ∈ R) : g ^ 16 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp h2 ⟨g, hg⟩
  rw [Subgroup.orderOf_mk] at hk
  have hdvd : orderOf g ∣ 5040 := by
    have := orderOf_dvd_card (G := Perm (Fin 7)) (x := g)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  rw [hk] at hdvd
  have hk4 : k ≤ 4 := by
    by_contra hk4
    have h32 : 2 ^ 5 ∣ 5040 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
    exact absurd h32 (by decide)
  rw [← orderOf_dvd_iff_pow_eq_one, hk]
  exact Nat.pow_dvd_pow 2 hk4

theorem quaternion_power_two_isPGroup (k : ℕ) : IsPGroup 2 (QuaternionGroup (2 ^ k)) := by
  refine IsPGroup.of_card (n := k + 2) ?_
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  ring

theorem rcn_exists_orderOf_eq {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {A : Subgroup G} (hA : IsPGroup p A) (hne : A ≠ ⊥) :
    ∃ a ∈ A, orderOf a = p := by
  rcases hA.card_eq_or_dvd with h | h
  · exact absurd (Subgroup.eq_bot_of_card_eq A h) hne
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
    exact ⟨x, x.2, by rw [Subgroup.orderOf_coe, hx]⟩

theorem relIndex_pow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {Q : Subgroup G}
    (hQ : IsPGroup p Q) (N : Subgroup G) : ∃ k : ℕ, N.relIndex Q = p ^ k := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hQ
  have h1 := Subgroup.index_mul_card (N.subgroupOf Q)
  have hdvd : (N.subgroupOf Q).index ∣ p ^ n := ⟨_, by rw [← hn, ← h1]⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  exact ⟨m, hm⟩

theorem res1L2B_isPGroup_zpowers {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {x : G}
    (hx : x ^ p = 1) : IsPGroup p (Subgroup.zpowers x) := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1
    (orderOf_dvd_of_pow_eq_one (n := p ^ 1) (by simpa using hx))
  exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])

theorem sevenFalse_isPGroup_seven {B : Type} [Group B] {b : B}
    (hb : b ^ 7 = 1) : IsPGroup 7 (Subgroup.zpowers b : Subgroup B) := by
  have hdvd : orderOf b ∣ 7 := orderOf_dvd_of_pow_eq_one hb
  have hcard : Nat.card (Subgroup.zpowers b) ∣ 7 := by rwa [Nat.card_zpowers]
  rcases (Nat.dvd_prime Nat.prime_seven).1 hcard with h | h
  · exact IsPGroup.of_card (p := 7) (n := 0) (by rw [h, pow_zero])
  · exact IsPGroup.of_card (p := 7) (n := 1) (by rw [h, pow_one])

theorem sq_dvd_card_of_not_isCyclic {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) : p ^ 2 ∣ Nat.card P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rw [hk]
  apply pow_dvd_pow
  by_contra hlt
  have hk1 : k = 0 ∨ k = 1 := by omega
  rcases hk1 with rfl | rfl
  · rw [pow_zero] at hk
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hk).1
    exact hnc isCyclic_of_subsingleton
  · rw [pow_one] at hk
    exact hnc (isCyclic_of_prime_card hk)

theorem szh1c_not_isPGroup_quotient_center {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hc : commutator G = ⊤)
    [hs : IsSimpleGroup (G ⧸ Subgroup.center G)] :
    ¬ IsPGroup p (G ⧸ Subgroup.center G) := by
  intro hpg
  have hbot : (⊥ : Subgroup (G ⧸ Subgroup.center G)) < Subgroup.center (G ⧸ Subgroup.center G) :=
    hpg.bot_lt_center
  have htop : Subgroup.center (G ⧸ Subgroup.center G) = ⊤ :=
    (hs.eq_bot_or_eq_top_of_normal (Subgroup.center (G ⧸ Subgroup.center G))).resolve_left hbot.ne'
  have hcomm_bot : commutator (G ⧸ Subgroup.center G) = ⊥ :=
    (commutator_eq_bot_iff_center_eq_top _).mpr htop
  have hsurj : Function.Surjective
      (QuotientGroup.mk' (Subgroup.center G) : G →* G ⧸ Subgroup.center G) :=
    QuotientGroup.mk'_surjective _
  have key : (commutator G).map (QuotientGroup.mk' (Subgroup.center G)) =
      commutator (G ⧸ Subgroup.center G) := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hsurj, _root_.commutator_def]
  have hcomm_top : commutator (G ⧸ Subgroup.center G) = ⊤ := by
    rw [← key, hc]
    exact Subgroup.map_top_of_surjective _ hsurj
  have h1 : (⊤ : Subgroup (G ⧸ Subgroup.center G)) = ⊥ := hcomm_top.symm.trans hcomm_bot
  obtain ⟨z, hz⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
  have hz' : z ∈ (⊥ : Subgroup (G ⧸ Subgroup.center G)) := by
    rw [← h1]
    exact Subgroup.mem_top z
  exact hz (Subgroup.mem_bot.mp hz')

theorem two_in_odd_eq_bot {G : Type*} [Group G] [Finite G]
    (T M : Subgroup G) (htwo : IsPGroup 2 T) (hodd : Odd (Nat.card M)) (hle : T ≤ M) :
    T = ⊥ := by
  apply T.eq_bot_iff_card.mpr
  have hoddT := hodd.of_dvd_nat (Subgroup.card_dvd_of_le hle)
  rcases htwo.card_eq_or_dvd with hone | hdivides
  · exact hone
  · exact (hoddT.not_two_dvd_nat hdivides).elim

theorem zjr_isPGroup_zpowers {p : ℕ} {Y : Type*} [Group Y] {x : Y} (hx : x ^ p = 1) :
    IsPGroup p (Subgroup.zpowers x) :=
  IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hx)

section

open Equiv Equiv.Perm
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isPGroup_of_forall_pow {V : Subgroup G} (hV : ∀ w ∈ V, ∃ k : ℕ, w ^ 2 ^ k = 1) : IsPGroup 2 V := by
  intro x
  obtain ⟨k, hk⟩ := hV x.1 x.2
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

end

section

open Subgroup
variable {E : Type*} [Group E]

theorem exists_pow_mem_of_sup_eq_top {X T : Subgroup E} [X.Normal] (hT : IsPGroup 2 T)
    (hXT : X ⊔ T = ⊤) (g : E) : ∃ k : ℕ, g ^ 2 ^ k ∈ X := by
  have hg : g ∈ ((X ⊔ T : Subgroup E) : Set E) := by
    rw [hXT]
    exact mem_top g
  rw [normal_mul] at hg
  obtain ⟨x, hx, t, ht, rfl⟩ := hg
  obtain ⟨k, hk⟩ := hT ⟨t, ht⟩
  refine ⟨k, ?_⟩
  have htk : t ^ 2 ^ k = 1 := congrArg Subtype.val hk
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff x).mpr hx, one_mul, ← QuotientGroup.mk_pow, htk,
    QuotientGroup.mk_one]

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem exists_mem_normalizer_ssub_twoGroup [Finite G] {R₀ R₁ : Subgroup G} (hR₁ : IsPGroup 2 R₁)
    (h : R₀ < R₁) : ∃ g ∈ R₁, g ∈ normalizer (R₀ : Set G) ∧ g ∉ R₀ := by
  have : Group.IsNilpotent R₁ := hR₁.isNilpotent
  have hlt : R₀.subgroupOf R₁ < ⊤ :=
    lt_top_iff_ne_top.2 fun h' => not_le_of_gt h (Subgroup.subgroupOf_eq_top.1 h')
  obtain ⟨x, hxn, hxR⟩ := exists_mem_notMem_of_lt
    ((Group.normalizerCondition_of_isNilpotent (G := R₁)) _ hlt)
  have hx : x ∈ (normalizer (R₀ : Set G)).subgroupOf R₁ := by
    rw [Subgroup.subgroupOf_normalizer_eq h.le]
    exact hxn
  exact ⟨x, x.2, hx, fun hg => hxR (Subgroup.mem_subgroupOf.2 hg)⟩

theorem harE16_exists_mem_center [Finite G] {R C : Subgroup G} (hR : IsPGroup 2 R) (hCR : C ≤ R)
    (hRN : R ≤ normalizer (C : Set G)) (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 1 ∧ ∀ r ∈ R, r * c = c * r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥R := hR.isNilpotent
  have : (C.subgroupOf R).Normal := normal_subgroupOf_of_le_normalizer hRN
  have hne : C.subgroupOf R ≠ ⊥ := by
    intro h
    apply hC
    rw [← map_subgroupOf_eq_of_le hCR, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  refine ⟨y, (mem_inf.mp hy).1, fun h => hy1 (Subtype.ext (Subtype.ext h)), fun r hr => ?_⟩
  have h1 := mem_center_iff.mp (mem_inf.mp hy).2 ⟨r, hr⟩
  exact congrArg Subtype.val h1

theorem inf_centralizer_ne_bot_of_normalized [Finite G] {S W : Subgroup G} (hS : IsPGroup 2 S) (hWS : W ≤ S)
    (hn : S ≤ normalizer (W : Set G)) (hW : W ≠ ⊥) : W ⊓ centralizer (S : Set G) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent S := hS.isNilpotent
  have hN : (W.subgroupOf S).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hn
  have hne : W.subgroupOf S ≠ ⊥ := by
    intro h
    apply hW
    rw [← Subgroup.map_subgroupOf_eq_of_le hWS, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hyC : (y : G) ∈ centralizer (S : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)
  intro h
  have hmem : (y : G) ∈ W ⊓ centralizer (S : Set G) := ⟨hy.1, hyC⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact hy1 (Subtype.ext (Subtype.ext hmem))

theorem isPGroup_two_zpowers_of_mul_self {a : G} (ha : a * a = 1) : IsPGroup 2 (zpowers a) := by
  have h : orderOf a ∣ 2 ^ 1 := orderOf_dvd_of_pow_eq_one (by rw [pow_one, sq]; exact ha)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hk])

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem coprime_natCard_of_isPGroup_of_not_dvd {p : ℕ} (hp : p.Prime) {A N : Subgroup G}
    (hA : IsPGroup p ↥A) (hN : ¬ p ∣ Nat.card ↥N) :
    (Nat.card ↥A).Coprime (Nat.card ↥N) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hA.exists_card_eq
  rw [hn]
  exact (hp.coprime_iff_not_dvd.2 hN).pow_left n

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G] {q : ℕ}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem prime_dvd_natCard_of_isPGroup_of_ne_bot {H : Subgroup G} (hq : q.Prime)
    (hH : IsPGroup q H) (hne : H ≠ ⊥) : q ∣ Nat.card ↥H := by
  have := Fact.mk hq
  obtain ⟨n, hn⟩ := hH.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (Subgroup.card_eq_one.1 (by simpa using hn))
  rw [hn]
  exact dvd_pow_self q hn0

end

section

open Subgroup
variable {G : Type} [Group G]

theorem card_le_of_isPGroup_le [Finite G] {B W : Subgroup G} (hB : IsPGroup 3 B) (hBW : B ≤ W) :
    Nat.card B ≤ 3 ^ (Nat.card W).factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hB
  rw [hk]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h := Subgroup.card_dvd_of_le hBW
  rw [hk] at h
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Nat.card_pos.ne').mp h

theorem eq_bot_of_two_group_odd [Finite G] {H : Subgroup G} (hH : IsPGroup 2 H)
    (hodd : Odd (Nat.card H)) : H = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hH
  rcases n with _ | n
  · exact card_eq_one.mp (by simpa using hn)
  · rw [hn, pow_succ] at hodd
    exact absurd hodd (by simp [Nat.not_odd_iff_even, parity_simps])

theorem ggEq_one_of_mem_odd_of_mem_two [Finite G] {N P : Subgroup G} (hN : Odd (Nat.card N))
    (hP : IsPGroup 2 P) {y : G} (hyN : y ∈ N) (hyP : y ∈ P) : y = 1 := by
  have h1 : orderOf y ∣ Nat.card N := by
    simpa using orderOf_dvd_natCard (⟨y, hyN⟩ : N)
  obtain ⟨k, hk⟩ := hP ⟨y, hyP⟩
  have h2 : orderOf y ∣ 2 ^ k := by
    have := orderOf_dvd_of_pow_eq_one hk
    simpa using this
  have hcop : Nat.Coprime (Nat.card N) (2 ^ k) := (Nat.coprime_two_right.mpr hN).pow_right k
  have h3 : orderOf y ∣ 1 := hcop ▸ Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

theorem ksm_two_part [Finite G] (c : G) :
    ∃ m : ℕ, Odd m ∧ IsPGroup 2 (zpowers (c ^ m)) := by
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos c).ne'
  refine ⟨m, hm, IsPGroup.of_card (n := k) ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hm.pos.ne' (Dvd.intro_left (2 ^ k) hn.symm), hn]
  exact Nat.mul_div_cancel _ hm.pos

theorem sec63PT_isPGroup_subgroupOf {Y P : Subgroup G} (_hPY : P ≤ Y) (hP : IsPGroup 2 P) :
    IsPGroup 2 (P.subgroupOf Y) :=
  hP.comap_subtype

theorem two_dvd_card_of_isPGroup [Finite G] {T : Subgroup G} (h2 : IsPGroup 2 T) (hT : T ≠ ⊥) :
    2 ∣ Nat.card T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases h2.card_eq_or_dvd with h | h
  · exact absurd (Subgroup.card_eq_one.1 h) hT
  · exact h

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem eq_of_normalizer_le {P S : Subgroup G} (hP : IsPGroup 2 P)
    (hSP : S ≤ P) (h : ∀ x ∈ P, x ∈ normalizer (S : Set G) → x ∈ S) : S = P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥P := hP.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := ↥P)
  have hnorm : normalizer ((S.subgroupOf P : Subgroup ↥P) : Set ↥P) = S.subgroupOf P := by
    refine le_antisymm (fun x hx => ?_) (le_normalizer)
    rw [mem_subgroupOf]
    refine h x x.2 (mem_normalizer_iff.2 fun s => ?_)
    constructor
    · intro hs
      have := (mem_normalizer_iff.1 hx ⟨s, hSP hs⟩).1 (by rw [mem_subgroupOf]; exact hs)
      rwa [mem_subgroupOf] at this
    · intro hs
      have hsP : s ∈ P := by
        have := hSP hs
        have h2 : x⁻¹ * (x * s * x⁻¹) * x ∈ P := P.mul_mem (P.mul_mem (P.inv_mem x.2) this) x.2
        simpa [mul_assoc] using h2
      have := (mem_normalizer_iff.1 hx ⟨s, hsP⟩).2 (by rw [mem_subgroupOf]; exact hs)
      rwa [mem_subgroupOf] at this
  have htop := (normalizerCondition_iff_only_full_group_self_normalizing.1 hnc) _ hnorm
  refine le_antisymm hSP (fun x hx => ?_)
  have : (⟨x, hx⟩ : ↥P) ∈ S.subgroupOf P := by rw [htop]; exact mem_top _
  exact this

theorem exists_central_involution_of_isPGroup {Q : Subgroup G} (hQ : IsPGroup 2 Q)
    (hne : Q ≠ ⊥) : ∃ q ∈ Q, orderOf q = 2 ∧ ∀ q' ∈ Q, q * q' = q' * q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).2 hne
  have hZ := hQ.center_nontrivial
  have hZ2 : IsPGroup 2 (Subgroup.center Q) := hQ.to_subgroup _
  obtain ⟨n, hn, hcard⟩ := hZ2.nontrivial_iff_card.1 hZ
  have hdvd : 2 ∣ Nat.card (Subgroup.center Q) := by
    rw [hcard]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  refine ⟨((x : Q) : G), (x : Q).2, ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hx]
  · intro q' hq'
    have := Subgroup.mem_center_iff.1 x.2 ⟨q', hq'⟩
    exact congrArg Subtype.val this.symm

theorem exists_central_involution_of_ne_bot {S : Subgroup G} (hS : IsPGroup 2 S) (hS1 : S ≠ ⊥) :
    ∃ e ∈ S, orderOf e = 2 ∧ ∀ x ∈ S, x * e = e * x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial S := (nontrivial_iff_ne_bot S).mpr hS1
  have hlt := hS.bot_lt_center
  have hZ : IsPGroup 2 (center S) := hS.to_subgroup _
  have hZ1 : Nontrivial (center S) := (nontrivial_iff_ne_bot _).mpr hlt.ne'
  obtain ⟨n, hn0, hn⟩ := hZ.nontrivial_iff_card.mp hZ1
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 2 (hn ▸ dvd_pow_self 2 (by omega))
  refine ⟨((c : S) : G), (c : S).2, ?_, fun x hx => ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hc]
  · have h1 := mem_center_iff.mp c.2 ⟨x, hx⟩
    exact congrArg Subtype.val h1

theorem exists_fixed_conj_of_odd {T : Subgroup G} (hT : IsPGroup 2 T) {Ω : Set G}
    (hΩ : ∀ t ∈ T, ∀ y ∈ Ω, t * y * t⁻¹ ∈ Ω) (hodd : Odd (Nat.card Ω)) :
    ∃ y ∈ Ω, ∀ t ∈ T, t * y * t⁻¹ = y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction T Ω :=
    { smul := fun t y => ⟨(t : G) * y * (t : G)⁻¹, hΩ t t.2 y y.2⟩
      one_smul := fun y => Subtype.ext (show ((1 : T) : G) * y * ((1 : T) : G)⁻¹ = y by
        rw [OneMemClass.coe_one, one_mul, inv_one, mul_one])
      mul_smul := fun t s y => Subtype.ext (show ((t * s : T) : G) * y * ((t * s : T) : G)⁻¹ =
          (t : G) * ((s : G) * y * (s : G)⁻¹) * (t : G)⁻¹ by
        rw [Subgroup.coe_mul]
        group) }
  have hmod := hT.card_modEq_card_fixedPoints Ω
  have hne : (MulAction.fixedPoints T Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hmod
    have h0 : Nat.card (∅ : Set Ω) = 0 := by simp
    rw [h0] at hmod
    have := Nat.odd_iff.mp hodd
    rw [Nat.ModEq] at hmod
    omega
  obtain ⟨⟨y, hy⟩, hfix⟩ := hne
  refine ⟨y, hy, fun t ht => ?_⟩
  have := hfix ⟨t, ht⟩
  exact congrArg Subtype.val this

theorem exists_involution_center {S N : Subgroup G} (hS : IsPGroup 2 S) (hNS : N ≤ S)
    (hSN : S ≤ normalizer (N : Set G)) (hN : N ≠ ⊥) :
    ∃ u ∈ N, orderOf u = 2 ∧ ∀ s ∈ S, s * u = u * s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent S := hS.isNilpotent
  have hM : N.subgroupOf S ≠ ⊥ := by
    intro h
    apply hN
    rw [eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hNS hx⟩ : S) ∈ N.subgroupOf S := mem_subgroupOf.mpr hx
    rw [h, mem_bot] at hmem
    rw [mem_bot]
    exact congrArg Subtype.val hmem
  have hMn : (N.subgroupOf S).Normal := ⟨fun x hx g => by
    rw [mem_subgroupOf] at hx ⊢
    exact (mem_normalizer_iff.mp (hSN g.2) x).mp hx⟩
  have h := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
  have hZp : IsPGroup 2 ↥(N.subgroupOf S ⊓ center S) := hS.to_subgroup _
  rcases hZp.card_eq_or_dvd with h1 | h2
  · exact absurd (Subgroup.card_eq_one.mp h1) h
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 h2
  refine ⟨((y : S) : G), mem_subgroupOf.mp (mem_inf.mp y.2).1, ?_, fun s hs => ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hy]
  · exact congrArg Subtype.val (mem_center_iff.mp (mem_inf.mp y.2).2 ⟨s, hs⟩)

theorem exists_mem_normalizer_not_mem_of_lt_isPGroup_two {S T : Subgroup G} (hT : IsPGroup 2 T) (hST : S < T) :
    ∃ w ∈ T, w ∈ normalizer (S : Set G) ∧ w ∉ S := by
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnc : NormalizerCondition T := Group.normalizerCondition_of_isNilpotent (G := T)
  have hS' : S.subgroupOf T < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact absurd htop (not_le_of_gt hST)
  have hlt := hnc _ hS'
  obtain ⟨x, hxN, hxS⟩ := exists_mem_notMem_of_lt hlt
  refine ⟨x, x.2, ?_, fun hx => hxS (Subgroup.mem_subgroupOf.2 hx)⟩
  have hxsub : x ∈ (normalizer (S : Set G)).subgroupOf T := by
    rw [Subgroup.subgroupOf_normalizer_eq hST.le]
    exact hxN
  exact Subgroup.mem_subgroupOf.1 hxsub

theorem exists_mem_normalizer_of_lt {S T : Subgroup G} (hT : IsPGroup 2 T)
    (hST : S < T) : ∃ x ∈ T, x ∉ S ∧ x ∈ normalizer (S : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent T := hT.isNilpotent
  have hlt : S.subgroupOf T < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hST.not_ge fun x hx => ?_
    have hx' : (⟨x, hx⟩ : T) ∈ S.subgroupOf T := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp hx'
  obtain ⟨y, hyN, hyS⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent (G := T) _ hlt)
  refine ⟨y, y.2, fun h => hyS (mem_subgroupOf.mpr h), ?_⟩
  have hy : y ∈ (normalizer (S : Set G)).subgroupOf T := by
    rw [subgroupOf_normalizer_eq hST.le]
    exact hyN
  exact mem_subgroupOf.mp hy

theorem exists_sq_eq_one_ne_one {X : Subgroup G} (hX : IsPGroup 2 X) (hX1 : X ≠ ⊥) :
    ∃ x ∈ X, x ^ 2 = 1 ∧ x ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Nat.card X := by
    rcases hX.card_eq_or_dvd with h | h
    · exact absurd ((eq_bot_iff_card X).mpr h) hX1
    · exact h
  obtain ⟨⟨x, hx⟩, hx2⟩ := exists_prime_orderOf_dvd_card' (G := X) 2 h2
  rw [Subgroup.orderOf_mk] at hx2
  exact ⟨x, hx, by rw [← hx2]; exact pow_orderOf_eq_one x,
    fun h => by rw [h, orderOf_one] at hx2; norm_num at hx2⟩

theorem inf_center_ne_bot' {T V : Subgroup G} (hT : IsPGroup 2 T) (hVT : V ≤ T)
    (hTV : T ≤ normalizer (V : Set G)) (hV : V ≠ ⊥) :
    V ⊓ (T ⊓ centralizer (T : Set G)) ≠ ⊥ := by
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnormal : (V.subgroupOf T).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hTV
  have hne : V.subgroupOf T ≠ ⊥ := by
    intro h
    apply hV
    rw [← Subgroup.map_subgroupOf_eq_of_le hVT, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hyC : (y : G) ∈ centralizer (T : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)
  intro h
  have hmem : (y : G) ∈ V ⊓ (T ⊓ centralizer (T : Set G)) := ⟨hy.1, y.2, hyC⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact hy1 (Subtype.ext (Subtype.ext hmem))

omit [Finite G] in
theorem inf_centralizer_ne_bot_of_normalizes [Finite G] {p : ℕ} [Fact p.Prime] {P W : Subgroup G}
    (hP : IsPGroup p P) (hWP : W ≤ P) (hnorm : P ≤ normalizer (W : Set G)) (hW : W ≠ ⊥) :
    W ⊓ centralizer (P : Set G) ≠ ⊥ := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hnormal : (W.subgroupOf P).Normal := normal_subgroupOf_of_le_normalizer hnorm
  have hne : W.subgroupOf P ≠ ⊥ := by
    intro h
    apply hW
    rw [← map_subgroupOf_eq_of_le hWP, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hyC : (y : G) ∈ centralizer (P : Set G) := by
    rw [mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (mem_center_iff.mp hy.2 ⟨t, ht⟩)
  intro h
  have hmem : (y : G) ∈ W ⊓ centralizer (P : Set G) := ⟨hy.1, hyC⟩
  rw [h, mem_bot] at hmem
  exact hy1 (Subtype.ext (Subtype.ext hmem))

omit [Finite G] in
theorem isPGroup_zpowers_of_mul_self {z : G} (hz2 : z * z = 1) : IsPGroup 2 (zpowers z) := by
  refine IsPGroup.of_card_dvd_pow (n := 1) ?_
  rw [Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one (by rw [Nat.pow_one, sq]; exact hz2)

omit [Finite G] in
theorem not_mem_of_cube {Q : Subgroup G} (hQ : IsPGroup 2 Q) {w : G} (hw3 : w ^ 3 = 1)
    (hw1 : w ≠ 1) : w ∉ Q := by
  intro hw
  obtain ⟨n, hn⟩ := hQ ⟨w, hw⟩
  have h1 : w ^ 2 ^ n = 1 := by simpa using congrArg Subtype.val hn
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : orderOf w ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one h1
  rw [orderOf_eq_prime hw3 hw1] at h2
  have h3 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
  omega

theorem odd_card_of_isPGroup_three {Q : Subgroup G} (hQ : IsPGroup 3 ↥Q) : Odd (Nat.card Q) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  rw [hk]
  exact Odd.pow (by decide)

omit [Finite G] in
theorem uc22pws_eq_one_of_mem_inf {T B : Subgroup G} (hT : IsPGroup 2 T) (hB : Odd (Nat.card B)) {x : G}
    (hxB : x ∈ B) (hxT : x ∈ T) : x = 1 := by
  obtain ⟨k, hk⟩ := hT ⟨x, hxT⟩
  have h1 : x ^ (2 ^ k) = 1 := by simpa using congrArg Subtype.val hk
  have h2 : x ^ Nat.card B = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hxB⟩ : B)))
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [(Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hB)).gcd_eq_one] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {S : Subgroup G} {Z : Subgroup G}

theorem le_centralizer_of_normal_of_card (hSp : IsPGroup 3 S) (hZS : Z ≤ S)
    (hN : S ≤ Subgroup.normalizer (Z : Set G)) (hcard : Nat.card Z = 3) :
    Z ≤ Subgroup.centralizer (S : Set G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Group.IsNilpotent S := hSp.isNilpotent
  have hZcard : Nat.card (Z.subgroupOf S) = 3 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZS).toEquiv, hcard]
  have hnormal : (Z.subgroupOf S).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hN
  have hne : Z.subgroupOf S ≠ ⊥ := by
    intro hbot
    have h1 := hZcard
    rw [hbot, Subgroup.card_bot] at h1
    omega
  set H : Subgroup ↥S := Z.subgroupOf S ⊓ Subgroup.center ↥S with hH
  have hinter : H ≠ ⊥ := by
    rw [hH]
    exact Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  have hdvd : Nat.card H ∣ 3 := by
    rw [hH, ← hZcard]
    exact Subgroup.card_dvd_of_le inf_le_left
  have hne1 : Nat.card H ≠ 1 := fun h1 => hinter ((Subgroup.card_eq_one).mp h1)
  have hcardinf : Nat.card H = Nat.card (Z.subgroupOf S) := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact absurd h hne1
    · rw [h, hZcard]
  have heq : H = Z.subgroupOf S := by
    rw [hH]
    exact Subgroup.eq_of_le_of_card_ge inf_le_left (le_of_eq hcardinf.symm)
  intro z hz
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have hz' : (⟨z, hZS hz⟩ : S) ∈ Z.subgroupOf S := Subgroup.mem_subgroupOf.mpr hz
  have hzc : (⟨z, hZS hz⟩ : S) ∈ Subgroup.center ↥S := by
    have hmem : (⟨z, hZS hz⟩ : S) ∈ H := by rw [heq]; exact hz'
    rw [hH] at hmem
    exact hmem.2
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hzc ⟨y, hy⟩)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G}

omit [Finite G] in
theorem mem_of_central_two {C S : Subgroup G} (hSC : S ≤ C) (hS2 : IsPGroup 2 S)
    (hSidx : ¬ 2 ∣ S.relIndex C) {t : G} (htC : t ∈ C) (ht2 : t * t = 1)
    (hcen : ∀ c ∈ C, c * t = t * c) : t ∈ S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set tC : ↥C := ⟨t, htC⟩ with htCdef
  have htsq : tC * tC = 1 := Subtype.ext ht2
  have hnorm : (zpowers tC).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    have hc : g * tC = tC * g := Subtype.ext (by simpa using hcen g.1 g.2)
    have : g * tC ^ k * g⁻¹ = tC ^ k := by
      rw [(Commute.zpow_right (show Commute g tC from hc) k).eq]
      simp
    rw [this]
    exact zpow_mem_zpowers _ _
  have hpt : IsPGroup 2 (zpowers tC) := by
    have hdvd : orderOf tC ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact htsq)
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
    · refine IsPGroup.of_card (n := 0) ?_
      rw [Nat.card_zpowers, h]
      simp
    · refine IsPGroup.of_card (n := 1) ?_
      rw [Nat.card_zpowers, h]
      simp
  have hSp : IsPGroup 2 (S.subgroupOf C) :=
    IsPGroup.of_equiv hS2 (Subgroup.subgroupOfEquivOfLe hSC).symm
  have hidx : ¬ 2 ∣ (S.subgroupOf C).index := hSidx
  have hle := hpt.le_sylow_of_normal (hSp.toSylow hidx)
  have htm : tC ∈ (hSp.toSylow hidx : Subgroup ↥C) := hle (mem_zpowers tC)
  exact htm

end

section

open Subgroup
variable {H : Type} [Group H]

theorem odd_orderOf_of_mem_isPGroup_three {Q : Subgroup H} (hQ : IsPGroup 3 Q) {x : H}
    (hx : x ∈ Q) : Odd (orderOf x) := by
  obtain ⟨k, hk⟩ := hQ ⟨x, hx⟩
  have h : x ^ 3 ^ k = 1 := by simpa using congrArg Subtype.val hk
  exact Odd.of_dvd_nat (Odd.pow (by decide)) (orderOf_dvd_of_pow_eq_one h)

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H]

theorem three_mul_card_le {X Y : Subgroup H} (hY : IsPGroup 3 Y) (hXY : X < Y) :
    3 * Nat.card X ≤ Nat.card Y := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hX : IsPGroup 3 X := hY.to_le hXY.le
  obtain ⟨a, ha⟩ := hX.exists_card_eq
  obtain ⟨b, hb⟩ := hY.exists_card_eq
  have hne : Nat.card X ≠ Nat.card Y := fun h =>
    hXY.ne (Subgroup.eq_of_le_of_card_ge hXY.le h.ge)
  have hlt : a < b := by
    have hle : a ≤ b := by
      have := Subgroup.card_le_of_le hXY.le
      rw [ha, hb] at this
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    rcases hle.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [ha, hb, h]) hne
  rw [ha, hb, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) hlt

end

section

open Subgroup
variable {K : Type*} [Group K]

theorem eq_one_of_mem_two_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {N A : Subgroup K} (hN : IsPGroup 2 N)
    (hA : IsPGroup p A) {x : K} (hxN : x ∈ N) (hxA : x ∈ A) : x = 1 := by
  obtain ⟨m, hm⟩ := hN ⟨x, hxN⟩
  obtain ⟨k, hk⟩ := hA ⟨x, hxA⟩
  have hm' : x ^ 2 ^ m = 1 := by simpa using congrArg Subtype.val hm
  have hk' : x ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hcop : Nat.Coprime (2 ^ m) (p ^ k) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have h1 := orderOf_dvd_of_pow_eq_one hm'
  have h2 := orderOf_dvd_of_pow_eq_one hk'
  have h3 : orderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem odd_natCard_of_isPGroup [Finite X] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Subgroup X}
    (hP : IsPGroup p P) : Odd (Nat.card P) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  rw [hn]
  exact (Nat.Prime.odd_of_ne_two Fact.out hp2).pow

end

section

open Subgroup
variable {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]

theorem le_of_isPGroup_of_not_dvd_relIndex {A C Q : Subgroup X} (hA : IsPGroup p A)
    (hAC : A ≤ C) (hidx : ¬ p ∣ A.relIndex C) (hQ : IsPGroup p Q) (hQC : Q ≤ C)
    (hQA : Q ≤ normalizer (A : Set X)) : Q ≤ A := by
  have hR : IsPGroup p ↥(Q ⊔ A) := hQ.to_sup_of_normal_right' hA hQA
  obtain ⟨k, hk⟩ := hR.exists_card_eq
  have hdvd : A.relIndex (Q ⊔ A) ∣ p ^ k := hk ▸ (A.subgroupOf (Q ⊔ A)).index_dvd_card
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
  have hmul := relIndex_mul_relIndex A (Q ⊔ A) C le_sup_right (sup_le hQC hAC)
  have hj0 : j = 0 := by
    by_contra hj0
    refine hidx ((dvd_pow_self p hj0).trans ?_)
    rw [← hj, ← hmul]
    exact dvd_mul_right _ _
  rw [hj0, pow_zero, relIndex_eq_one] at hj
  exact le_sup_left.trans hj

end

section

open Subgroup
variable {X : Type} [Group X]

theorem le_of_sylow_le [Finite X] {N U S : Subgroup X} (hUS : U ≤ S) (hSN : S ≤ N)
    (hS : IsPGroup 2 ↥S) (hU : ¬ 2 ∣ U.relIndex N) : S ≤ U := by
  have h1 := Subgroup.relIndex_mul_relIndex U S N hUS hSN
  have hdvd : U.relIndex S ∣ U.relIndex N := ⟨S.relIndex N, h1.symm⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card.1 hS)
  have h2 : U.relIndex S ∣ 2 ^ k := hk ▸ Subgroup.relIndex_dvd_card U S
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
  have : i = 0 := by
    by_contra hne
    apply hU
    refine dvd_trans ?_ hdvd
    rw [hi']
    exact dvd_pow_self 2 hne
  rw [this, pow_zero] at hi'
  exact Subgroup.relIndex_eq_one.1 hi'

theorem orderOf_ne_three_of_isPGroup {P : Subgroup X} (hP : IsPGroup 2 P) {y : X} (hy : y ∈ P) :
    orderOf y ≠ 3 := by
  intro h3
  obtain ⟨k, hk⟩ := hP ⟨y, hy⟩
  have hdvd : orderOf (⟨y, hy⟩ : P) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  rw [Subgroup.orderOf_mk, h3] at hdvd
  have := Nat.prime_three.dvd_of_dvd_pow hdvd
  norm_num at this

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem isPGroup_closure_of_pairwise {S : Set X} (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hs : ∀ x ∈ S, x * x = 1) : IsPGroup 2 (closure S) := by
  have hcomm : IsMulCommutative (closure S) :=
    Subgroup.isMulCommutative_closure fun x hx y hy _ => hc x hx y hy
  have hsq : ∀ x ∈ closure S, x * x = 1 := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy => exact hs y hy
    | one => exact mul_one 1
    | mul y z hy hz ihy ihz =>
      have hyz : y * z = z * y :=
        congrArg Subtype.val (hcomm.is_comm.comm (⟨y, hy⟩ : closure S) ⟨z, hz⟩)
      calc y * z * (y * z) = y * (z * y) * z := by group
        _ = y * (y * z) * z := by rw [hyz]
        _ = 1 := by rw [show y * (y * z) * z = y * y * (z * z) by group, ihy, ihz, one_mul]
    | inv y hy ih => rw [← mul_inv_rev, ih, inv_one]
  intro g
  exact ⟨1, Subtype.ext (by simpa [pow_two] using hsq g g.2)⟩

omit [Finite X] in
theorem isPGroup_two_zpowers_sup {u w : X} (hu : u * u = 1) (hw : w * w = 1) (huw : u * w = w * u) :
    IsPGroup 2 ↥(zpowers u ⊔ zpowers w) := by
  have hp : ∀ z : X, z * z = 1 → IsPGroup 2 (zpowers z) := by
    intro z hz
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hx
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one, SubgroupClass.coe_pow, OneMemClass.coe_one, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, sq, hz, one_zpow]
  refine IsPGroup.to_sup_of_normal_left' (hp u hu) (hp w hw) ?_
  rw [zpowers_le]
  refine Subgroup.centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun x hx => ?_)
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hx
  exact (Commute.zpow_left huw m).eq

omit [Finite X] in
theorem isPGroup_zpowers_of_orderOf {p : ℕ} {x : X} (hx : orderOf x = p) :
    IsPGroup p (zpowers x) := by
  refine IsPGroup.of_card (n := 1) ?_
  rw [Nat.card_zpowers, hx, pow_one]

omit [Finite X] in
theorem odd_orderOf_of_isPGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Subgroup X}
    (hP : IsPGroup p P) {x : X} (hx : x ∈ P) : Odd (orderOf x) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP ⟨x, hx⟩
  rw [Subgroup.orderOf_mk] at hk
  rw [hk]
  exact (hp.odd_of_ne_two hp2).pow

theorem sec11_exists_normalizing_of_lt {H P : Subgroup X} (hP : IsPGroup 2 P) (hHP : H ≤ P)
    (hne : H ≠ P) : ∃ x ∈ P, x ∉ H ∧ x ∈ normalizer (H : Set X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set IP : Subgroup P := H.subgroupOf P with hIP
  have hIPlt : IP < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne (le_antisymm hHP fun x hx => ?_)
    have : (⟨x, hx⟩ : P) ∈ IP := by rw [htop]; trivial
    exact mem_subgroupOf.mp this
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt : IP < normalizer (IP : Set P) := Group.normalizerCondition_of_isNilpotent IP hIPlt
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt hlt
  refine ⟨x, x.2, fun hx => hxnot (mem_subgroupOf.mpr hx), ?_⟩
  have hxsub : x ∈ (normalizer (H : Set X)).subgroupOf P := by
    rw [subgroupOf_normalizer_eq hHP]
    exact hxN
  exact mem_subgroupOf.mp hxsub

end

section

open Subgroup
variable {Y : Type} [Group Y]

theorem exists_le_normalizer_of_odd [Finite Y] {T : Subgroup Y} (hT : IsPGroup 2 T)
    {𝒮 : Set (Subgroup Y)}
    (h𝒮 : ∀ t ∈ T, ∀ V ∈ 𝒮, V.map (MulAut.conj t).toMonoidHom ∈ 𝒮)
    (hodd : Odd (Nat.card ↥𝒮)) : ∃ V ∈ 𝒮, T ≤ normalizer (V : Set Y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MulAction ↥T ↥𝒮 :=
    { smul := fun t V => ⟨V.1.map (MulAut.conj (t : Y)).toMonoidHom, h𝒮 t t.2 V.1 V.2⟩
      one_smul := fun V => Subtype.ext <| by
        change V.1.map (MulAut.conj ((1 : ↥T) : Y)).toMonoidHom = V.1
        ext x
        simp [Subgroup.mem_map]
      mul_smul := fun t t' V => Subtype.ext <| by
        change V.1.map (MulAut.conj ((t * t' : ↥T) : Y)).toMonoidHom =
          (V.1.map (MulAut.conj (t' : Y)).toMonoidHom).map (MulAut.conj (t : Y)).toMonoidHom
        rw [Subgroup.map_map]
        congr 1
        ext x
        simp [mul_assoc] }
  have h2 : ¬ 2 ∣ Nat.card ↥𝒮 := fun hd => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  obtain ⟨V, hV⟩ := hT.nonempty_fixed_point_of_prime_not_dvd_card ↥𝒮 h2
  refine ⟨V.1, V.2, fun t ht => ?_⟩
  have hmap : V.1.map (MulAut.conj t).toMonoidHom = V.1 := congrArg Subtype.val (hV ⟨t, ht⟩)
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := by simpa [MulAut.conj_apply] using hyx
    rwa [← this]

end

section

open scoped BigOperators Classical
variable {A : Type u} [Group A] [Fintype A]

omit [Fintype A] in
theorem zpowers_involution_pgroup (x : A) (hxorder : orderOf x = 2) :
    IsPGroup 2 (Subgroup.zpowers x) := by
  apply IsPGroup.of_card (n := 1)
  rw [Nat.card_zpowers, hxorder, pow_one]

end

section

open scoped IsMulCommutative
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem frattini_isPGroup_zpowers {x : G} (hx : x ^ 2 = 1) : IsPGroup 2 (zpowers x) := by
  intro ⟨y, hy⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hy
  refine ⟨1, Subtype.ext ?_⟩
  simp only [pow_one, SubgroupClass.coe_pow, OneMemClass.coe_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

theorem exists_ne_one_mem_centralizer {T U : Subgroup G} (hT : IsPGroup 2 T) (hUT : U ≤ T)
    (hUn : T ≤ Subgroup.normalizer (U : Set G)) (hU : U ≠ ⊥) :
    ∃ z ∈ U, z ≠ 1 ∧ z ∈ Subgroup.centralizer (T : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnormal : (U.subgroupOf T).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hUn
  have hne : U.subgroupOf T ≠ ⊥ := by
    intro h
    apply hU
    rw [← Subgroup.map_subgroupOf_eq_of_le hUT, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  refine ⟨y, hy.1, fun h => hy1 (Subtype.ext (Subtype.ext h)), ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)

end

section

open scoped IsMulCommutative MatrixGroups Matrix
variable {G : Type} [Group G]

theorem inf_centralizer_ne_bot_of_two [Finite G] {A B : Subgroup G} (hA : IsPGroup 2 A)
    (hB : IsPGroup 2 B) (hAB : A ≤ Subgroup.normalizer (B : Set G)) (hB1 : B ≠ ⊥) :
    B ⊓ Subgroup.centralizer (A : Set G) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set X := A ⊔ B with hX
  have hXp : IsPGroup 2 X := hA.to_sup_of_normal_right' hB hAB
  have hBX : B ≤ X := le_sup_right
  have hXN : X ≤ Subgroup.normalizer (B : Set G) := sup_le hAB Subgroup.le_normalizer
  have hBn : (B.subgroupOf X).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hBX).mpr hXN
  have : Group.IsNilpotent X := hXp.isNilpotent
  have hB1' : B.subgroupOf X ≠ ⊥ := by
    intro h
    apply hB1
    rw [eq_bot_iff]
    intro b hb
    have : (⟨b, hBX hb⟩ : X) ∈ B.subgroupOf X := Subgroup.mem_subgroupOf.mpr hb
    rw [h, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
  have h := Group.IsNilpotent.inf_center_ne_bot_of_normal hB1'
  obtain ⟨y, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  obtain ⟨hyB, hyZ⟩ := Subgroup.mem_inf.mp y.2
  intro h'
  apply hy1
  have hyZ' : (y : X) ∈ Subgroup.center X := hyZ
  have hmem : ((y : X) : G) ∈ B ⊓ Subgroup.centralizer (A : Set G) := by
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_subgroupOf.mp hyB, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp hyZ')
      ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩)
  rw [h', Subgroup.mem_bot] at hmem
  exact Subtype.ext (Subtype.ext hmem)

end

section

open scoped IsMulCommutative Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem exists_two_pow_mem_of_mem_sup {L T : Subgroup G} (hT : IsPGroup 2 T)
    (hTL : T ≤ normalizer (L : Set G)) {c : G} (hc : c ∈ L ⊔ T) : ∃ k : ℕ, c ^ 2 ^ k ∈ L := by
  have hc' : c ∈ (L : Set G) * (T : Set G) := by
    rw [← coe_mul_of_right_le_normalizer_left L T hTL]
    exact hc
  obtain ⟨l, hl, t, ht, rfl⟩ := hc'
  have key : ∀ n : ℕ, ∃ l' ∈ L, (l * t) ^ n = l' * t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨l', hl', h⟩ := ih
      refine ⟨l' * (t ^ n * l * (t ^ n)⁻¹), mul_mem hl' ?_, ?_⟩
      · exact (mem_normalizer_iff.1 (hTL (pow_mem ht n)) l).1 hl
      · rw [pow_succ, h]
        group
  obtain ⟨k, hk⟩ := hT ⟨t, ht⟩
  have htk : t ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨l', hl', h⟩ := key (2 ^ k)
  exact ⟨k, by rw [h, htk, mul_one]; exact hl'⟩

end

section

open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
theorem exists_pow_two_mem {K : Subgroup G} (hT2 : IsPGroup 2 ↥T)
    (hTK : T ≤ Subgroup.normalizer (K : Set G)) {x : G} (hx : x ∈ T ⊔ K) :
    ∃ b : ℕ, x ^ 2 ^ b ∈ K := by
  have hx' : x ∈ ((T ⊔ K : Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right T K hTK] at hx'
  obtain ⟨τ, hτ, m, hm, rfl⟩ := hx'
  have key : ∀ n : ℕ, ∃ m' ∈ K, (τ * m) ^ n = τ ^ n * m' := by
    intro n
    induction n with
    | zero => exact ⟨1, K.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨m', hm', e⟩ := ih
      refine ⟨τ⁻¹ * m' * τ * m, K.mul_mem ?_ hm, ?_⟩
      · have := (Subgroup.mem_normalizer_iff.mp (hTK (T.inv_mem hτ)) m').mp hm'
        simpa using this
      · rw [pow_succ, e, pow_succ]
        group
  obtain ⟨b, hb⟩ := hT2 ⟨τ, hτ⟩
  have hb' : τ ^ 2 ^ b = 1 := by simpa using congrArg Subtype.val hb
  obtain ⟨m', hm', e⟩ := key (2 ^ b)
  exact ⟨b, by rw [e, hb', one_mul]; exact hm'⟩

end

section

open scoped IsMulCommutative commutatorElement
variable {G : Type*} [Group G]

theorem exists_fixed_ne_one_of_isPGroup [Finite G] {P X : Subgroup G} (hP : IsPGroup 2 ↥P)
    (hPX : P ≤ Subgroup.normalizer (X : Set G)) (hX : IsPGroup 2 ↥X) (hne : X ≠ ⊥) :
    ∃ f ∈ X, f ≠ 1 ∧ ∀ t ∈ P, t * f * t⁻¹ = f := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction ↥P ↥X :=
    { smul := fun t x => ⟨(t : G) * x * (t : G)⁻¹,
        (Subgroup.mem_normalizer_iff.1 (hPX t.2) x).1 x.2⟩
      one_smul := fun x => by
        apply Subtype.ext
        change (1 : G) * (x : G) * (1 : G)⁻¹ = (x : G)
        simp
      mul_smul := fun a b x => by
        apply Subtype.ext
        change ((a : G) * (b : G)) * (x : G) * ((a : G) * (b : G))⁻¹ =
          (a : G) * ((b : G) * (x : G) * (b : G)⁻¹) * (a : G)⁻¹
        simp [mul_assoc] }
  let := act
  have hdvd : 2 ∣ Nat.card ↥X := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 hX
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hne ((Subgroup.eq_bot_iff_card X).2 (by rw [hn, pow_zero]))
    rw [hn]
    exact dvd_pow_self 2 hn0
  have h1 : (1 : ↥X) ∈ MulAction.fixedPoints ↥P ↥X := by
    rw [MulAction.mem_fixedPoints]
    intro t
    apply Subtype.ext
    change (t : G) * 1 * (t : G)⁻¹ = 1
    simp
  obtain ⟨b, hb, hab⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point ↥X hdvd h1
  refine ⟨b.1, b.2, fun hb1 => hab (Subtype.ext hb1.symm), fun t ht => ?_⟩
  exact congrArg Subtype.val (MulAction.mem_fixedPoints.1 hb ⟨t, ht⟩)

end

section

open scoped Matrix
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
theorem p5_isPGroup_zpowers {y : G} (h : y ^ 3 = 1) : IsPGroup 3 (Subgroup.zpowers y) := by
  intro ⟨g, hg⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  refine ⟨1, ?_⟩
  ext
  simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  simp [h]

end

section

open scoped MatrixGroups
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem exists_mem_normalizer_of_not_le_of_isPGroup {P Y : Subgroup G} (hP : IsPGroup 2 P)
    (hYP : Y ≤ P) (hne : ¬ P ≤ Y) : ∃ a ∈ P, a ∈ normalizer (Y : Set G) ∧ a ∉ Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set I := Y.subgroupOf P with hI
  have hIlt : I < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne fun x hx => ?_
    have : (⟨x, hx⟩ : P) ∈ I := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp this
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent (G := P) I hIlt
  obtain ⟨x, hxN, hxI⟩ := exists_mem_notMem_of_lt hlt
  have hxN' : (x : G) ∈ normalizer (Y : Set G) := by
    have : x ∈ (normalizer (Y : Set G)).subgroupOf P := by
      rw [subgroupOf_normalizer_eq hYP]
      exact hxN
    exact mem_subgroupOf.mp this
  exact ⟨x, x.2, hxN', fun hx => hxI (mem_subgroupOf.mpr hx)⟩

end

section

open scoped MatrixGroups
open Subgroup
variable {X : Type*} [Group X]

theorem injective_mk'_comp_of_isPGroup (O : Subgroup X) [O.Normal] (hO : Odd (Nat.card O))
    {Q : Subgroup X} (hQ : IsPGroup 2 Q) :
    Function.Injective ((QuotientGroup.mk' O).comp Q.subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hxO : (x : X) ∈ O := (QuotientGroup.eq_one_iff _).1 hx
  obtain ⟨k, hk⟩ := hQ x
  have h1 : orderOf (x : X) ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
  have h2 : orderOf (x : X) ∣ Nat.card O := by
    have := orderOf_dvd_natCard (⟨x, hxO⟩ : O)
    rwa [Subgroup.orderOf_mk] at this
  have hcop : Nat.Coprime (2 ^ k) (Nat.card O) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hO)
  exact Subtype.ext (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop h1 h2))

end

section

open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_of_mem_of_odd_of_isPGroup {A P : Subgroup G} (hA : Odd (Nat.card ↥A)) (hP : IsPGroup 2 ↥P) {x : G}
    (hx : x ∈ A) (hxP : x ∈ P) : x = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hxP⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h1 : orderOf x ∣ Nat.card ↥A := by
    have := orderOf_dvd_natCard (⟨x, hx⟩ : ↥A)
    rwa [Subgroup.orderOf_mk] at this
  have h2 : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk'
  have hcop : Nat.Coprime (Nat.card ↥A) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hA)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

end

section

open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem coprime_card_of_odd {X P : Subgroup G} (hX : Odd (Nat.card X)) (hP : IsPGroup 2 P) :
    Nat.Coprime (Nat.card X) (Nat.card P) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rw [hk]
  exact Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hX)

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem inf_eq_bot_of_pGroup_of_coprime {Q O : Subgroup G} (hQ3 : IsPGroup 3 Q) (hO3 : ¬ 3 ∣ Nat.card O) :
    Q ⊓ O = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hQ3) ⟨z, hz.1⟩
  have hzk : orderOf z = 3 ^ k := by rw [← hk, Subgroup.orderOf_mk]
  have hdvd : orderOf z ∣ Nat.card O := by
    have := orderOf_dvd_natCard (⟨z, hz.2⟩ : O)
    rwa [Subgroup.orderOf_mk] at this
  have hk0 : k = 0 := by
    by_contra hne
    exact hO3 ((dvd_pow_self 3 hne).trans (hzk ▸ hdvd))
  rw [hk0] at hzk
  exact mem_bot.mpr (orderOf_eq_one_iff.mp (by simpa using hzk))

end

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X]

theorem exists_mem_center_of_normal [Finite X] {W N : Subgroup X} (hW : IsPGroup 2 ↥W) (hNW : N ≤ W)
    (hN : ∀ w ∈ W, ∀ n ∈ N, w * n * w⁻¹ ∈ N) (hne : N ≠ ⊥) :
    ∃ n ∈ N, n ≠ 1 ∧ ∀ w ∈ W, w * n = n * w := by
  have : Group.IsNilpotent ↥W := hW.isNilpotent
  let H : Subgroup ↥W := N.subgroupOf W
  have hHn : H.Normal := ⟨fun n hn g => by
    have := hN (g : X) g.2 (n : X) (Subgroup.mem_subgroupOf.mp hn)
    rw [Subgroup.mem_subgroupOf]
    simpa using this⟩
  have hH : H ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro n hn
    have : (⟨n, hNW hn⟩ : ↥W) ∈ H := hn
    rw [h, Subgroup.mem_bot] at this
    exact (Subgroup.mem_bot).2 (congrArg Subtype.val this)
  have hK := Group.IsNilpotent.inf_center_ne_bot_of_normal hH
  obtain ⟨n, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
  have hnmem : (n : ↥W) ∈ H ⊓ center ↥W := n.2
  refine ⟨((n : ↥W) : X), hnmem.1, fun h1 => hn1 (Subtype.ext (Subtype.ext h1)), fun w hw => ?_⟩
  have := Subgroup.mem_center_iff.mp hnmem.2 ⟨w, hw⟩
  exact congrArg Subtype.val this

end

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem exists_fixed_mem_of_odd {V : Subgroup G} (hV : IsPGroup 2 ↥V) {C : Set G}
    (hC : ∀ v ∈ V, ∀ c ∈ C, v * c * v⁻¹ ∈ C) (hodd : Odd (Nat.card C)) :
    ∃ c ∈ C, ∀ v ∈ V, v * c * v⁻¹ = c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MulAction ↥V ↥C :=
    { smul := fun v c => ⟨(v : G) * c * (v : G)⁻¹, hC v v.2 c c.2⟩
      one_smul := fun c => Subtype.ext (by
        show ((1 : ↥V) : G) * c * ((1 : ↥V) : G)⁻¹ = c
        simp)
      mul_smul := fun v w c => Subtype.ext (by
        show ((v * w : ↥V) : G) * c * ((v * w : ↥V) : G)⁻¹ =
          (v : G) * ((w : G) * c * (w : G)⁻¹) * (v : G)⁻¹
        simp only [Subgroup.coe_mul]
        group) }
  have hnd : ¬ 2 ∣ Nat.card ↥C := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  obtain ⟨c, hc⟩ := hV.nonempty_fixed_point_of_prime_not_dvd_card ↥C hnd
  refine ⟨c, c.2, fun v hv => ?_⟩
  have h1 : (⟨v, hv⟩ : ↥V) • c = c := hc ⟨v, hv⟩
  exact congrArg Subtype.val h1

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

theorem card_eq_pow_of_dvd {p : ℕ} [hp : Fact p.Prime] {Y S : Subgroup G}
    (hS : IsPGroup p ↥S) (hSY : S ≤ Y)
    (hdvd : p ^ (Nat.card ↥Y).factorization p ∣ Nat.card ↥S) :
    Nat.card ↥S = p ^ (Nat.card ↥Y).factorization p := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hS
  have hY0 : Nat.card ↥Y ≠ 0 := Nat.card_pos.ne'
  have hkY : p ^ k ∣ Nat.card ↥Y := by
    rw [← hk]
    exact Subgroup.card_dvd_of_le hSY
  have hk' : k ≤ (Nat.card ↥Y).factorization p :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp.out hY0).1 hkY
  have hv : (Nat.card ↥Y).factorization p ≤ k := by
    rw [hk] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 hdvd
  rw [hk]
  congr 1
  omega

theorem coprime_card_of_two_of_odd {A M : Subgroup G} (hA : IsPGroup 2 A)
    (hM : Odd (Nat.card M)) : Nat.Coprime (Nat.card A) (Nat.card M) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hA
  rw [hb]
  exact Nat.Coprime.pow_left b (Nat.coprime_two_left.mpr hM)

theorem inf_eq_bot_of_two {P U : Subgroup G} (hP : IsPGroup 2 P)
    (hU : Odd (Nat.card U)) : P ⊓ U = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (Subgroup.disjoint_of_coprime_natCard ?_).eq_bot
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card).mp hP
  rw [hm]
  exact Nat.Coprime.pow_left m (Nat.coprime_two_left.mpr hU)

omit [Finite G] in
theorem inf_eq_bot_of_two_three {A B : Subgroup G} (hA : IsPGroup 2 A) (hB : IsPGroup 3 B) :
    A ⊓ B = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact disjoint_iff.mp (IsPGroup.disjoint_of_ne 2 3 (by norm_num) A B hA hB)

theorem le_of_le_sup {K T X : Subgroup G} (hT : IsPGroup 2 T)
    (hTN : T ≤ Subgroup.normalizer (K : Set G)) (hX : X ≤ K ⊔ T) (hXp : ⁅X, X⁆ = X) :
    X ≤ K := by
  set Y := K ⊔ T with hY
  have hKY : K ≤ Y := le_sup_left
  have hnorm : (K.subgroupOf Y).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKY).mpr
      (sup_le Subgroup.le_normalizer hTN)
  let π : ↥Y →* ↥Y ⧸ K.subgroupOf Y := QuotientGroup.mk' _
  have hmul : ((Y : Set G)) = (K : Set G) * (T : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left K T hTN
  have hQ2 : IsPGroup 2 (↥Y ⧸ K.subgroupOf Y) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have hy : (y : G) ∈ (K : Set G) * (T : Set G) := by
      rw [← hmul]; exact y.2
    obtain ⟨k, hk, t, ht, hkt⟩ := hy
    obtain ⟨n, hn⟩ := hT ⟨t, ht⟩
    refine ⟨n, ?_⟩
    have hyk : y = ⟨k, hKY hk⟩ * ⟨t, Subgroup.mem_sup_right ht⟩ := Subtype.ext hkt.symm
    have h1 : π ⟨k, hKY hk⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hk
    have h2 : (⟨t, Subgroup.mem_sup_right ht⟩ : ↥Y) ^ 2 ^ n = 1 := by
      apply Subtype.ext
      have := congrArg Subtype.val hn
      simpa using this
    show π y ^ 2 ^ n = 1
    rw [hyk, map_mul, h1, one_mul, ← map_pow, h2, map_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsolv : Group.IsSolvable (↥Y ⧸ K.subgroupOf Y) := by
    have : Group.IsNilpotent (↥Y ⧸ K.subgroupOf Y) := hQ2.isNilpotent
    infer_instance
  set X' := X.subgroupOf Y with hX'
  have hX'p : ⁅X', X'⁆ = X' := by
    apply Subgroup.map_injective Y.subtype_injective
    rw [Subgroup.map_commutator, hX', Subgroup.map_subgroupOf_eq_of_le hX, hXp]
  set H := X'.map π with hH
  have hHp : ⁅H, H⁆ = H := by
    rw [hH, ← Subgroup.map_commutator, hX'p]
  have hHperf : Group.IsPerfect ↥H := (Subgroup.isPerfect_iff (H := H)).2 hHp
  have hHs : Group.IsSolvable ↥H := inferInstance
  have hHbot : H = ⊥ := by
    by_contra hne
    have : Nontrivial ↥H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
    exact Group.IsPerfect.not_isSolvable ↥H hHs
  have hker : X' ≤ K.subgroupOf Y := by
    intro x hx
    have : π x ∈ H := Subgroup.mem_map_of_mem π hx
    rw [hHbot, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff _).mp this
  intro x hx
  have hxY : x ∈ Y := hX hx
  have h1 : (⟨x, hxY⟩ : ↥Y) ∈ X' := Subgroup.mem_subgroupOf.mpr hx
  exact Subgroup.mem_subgroupOf.mp (hker h1)

omit [Finite G] in
theorem zpowers_isPGroup_of_mem {X : Subgroup G} (hX : IsPGroup 3 X) {x : G} (hx : x ∈ X) :
    IsPGroup 3 (Subgroup.zpowers x) :=
  hX.to_le ((Subgroup.zpowers_le).mpr hx)

end

section

open scoped commutatorElement
open Subgroup
variable {C : Type*} [Group C] [Finite C] {p : ℕ} [Fact p.Prime]

theorem exists_pSubgroup_lift (N : Subgroup C) [N.Normal] {A₀ : Subgroup C} (hA₀ : IsPGroup p A₀)
    {E : Subgroup (C ⧸ N)} (hE : IsPGroup p E) (hAE : A₀.map (QuotientGroup.mk' N) ≤ E) :
    ∃ P : Subgroup C, IsPGroup p P ∧ A₀ ≤ P ∧ P.map (QuotientGroup.mk' N) = E := by
  classical
  set π := QuotientGroup.mk' N with hπ
  set M : Subgroup C := E.comap π with hM
  have hA₀M : A₀ ≤ M := fun a ha => hAE ⟨a, ha, rfl⟩
  let f : ↥M →* C ⧸ N := π.comp M.subtype
  have hfrange : f.range = E := by
    ext e
    constructor
    · rintro ⟨m, rfl⟩
      exact m.2
    · intro he
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective e
      exact ⟨⟨c, he⟩, rfl⟩
  have hA₀' : IsPGroup p (A₀.subgroupOf M) := hA₀.comap_subtype
  obtain ⟨P₀, hP₀⟩ := hA₀'.exists_le_sylow
  set Q₀ : Subgroup ↥M := (P₀ : Subgroup ↥M) with hQ₀
  refine ⟨Q₀.map M.subtype, P₀.isPGroup.map _, ?_, ?_⟩
  · intro a ha
    exact ⟨⟨a, hA₀M ha⟩, hP₀ (Subgroup.mem_subgroupOf.mpr ha), rfl⟩
  · have hpf : IsPGroup p f.range := by
      intro x
      obtain ⟨k, hk⟩ := hE ⟨x.1, by rw [← hfrange]; exact x.2⟩
      exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
    have hf' : Function.Surjective f.rangeRestrict := MonoidHom.rangeRestrict_surjective f
    have hT : ⊤ ≤ Q₀.map f.rangeRestrict :=
      (P₀.mapSurjective hf').maximal_isPGroup.2 (hpf.to_subgroup ⊤) le_top
    have hmap : Q₀.map f.rangeRestrict = ⊤ := top_le_iff.mp hT
    have hf'' : f = f.range.subtype.comp f.rangeRestrict := by ext; rfl
    have key : Q₀.map f = f.range := by
      calc Q₀.map f = (Q₀.map f.rangeRestrict).map f.range.subtype := by
            rw [Subgroup.map_map, ← hf'']
        _ = (⊤ : Subgroup f.range).map f.range.subtype := by rw [hmap]
        _ = f.range := by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    calc (Q₀.map M.subtype).map π = Q₀.map f := by rw [Subgroup.map_map]
      _ = f.range := key
      _ = E := hfrange

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem inf_center_ne_bot [Finite G] {T N : Subgroup G} (hT : IsPGroup 2 T)
    (hNT : N ≤ T) (hn : T ≤ normalizer (N : Set G)) (hN : N ≠ ⊥) :
    N ⊓ (T ⊓ centralizer (T : Set G)) ≠ ⊥ := by
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnormal : (N.subgroupOf T).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hn
  have hne : N.subgroupOf T ≠ ⊥ := by
    intro h
    apply hN
    rw [← Subgroup.map_subgroupOf_eq_of_le hNT, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hyC : (y : G) ∈ centralizer (T : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)
  intro h
  have hmem : (y : G) ∈ N ⊓ (T ⊓ centralizer (T : Set G)) := ⟨hy.1, y.2, hyC⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact hy1 (Subtype.ext (Subtype.ext hmem))

theorem isPGroup_closure_of_commute {s : Set G} (hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (hsq : ∀ a ∈ s, a * a = 1) : IsPGroup 2 (closure s) := by
  have hc := Subgroup.isMulCommutative_closure (k := s) fun a ha b hb _ => hcomm a ha b hb
  have key : ∀ x ∈ closure s, x * x = 1 := by
    intro x hx
    induction hx using closure_induction with
    | mem x hx => exact hsq x hx
    | one => exact mul_one 1
    | mul x y hx hy ihx ihy =>
      have hxy : x * y = y * x :=
        congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : closure s) ⟨y, hy⟩)
      calc x * y * (x * y) = x * (y * x) * y := by group
        _ = x * (x * y) * y := by rw [hxy]
        _ = (x * x) * (y * y) := by group
        _ = 1 := by rw [ihx, ihy, mul_one]
    | inv x _ ihx => rw [← mul_inv_rev, ihx, inv_one]
  intro g
  exact ⟨1, Subtype.ext (by rw [pow_one, pow_two]; exact key g g.2)⟩

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem exists_normalizing_sq [Finite G] {T P : Subgroup G} (hT : IsPGroup 2 T)
    (hPT : P ≤ T) (hne : P ≠ T) :
    ∃ g ∈ T, g ∈ normalizer (P : Set G) ∧ g ∉ P ∧ g * g ∈ P := by
  classical
  have : Fact (Nat.Prime 2) := Nat.fact_prime_two
  have : Group.IsNilpotent ↥T := IsPGroup.isNilpotent hT
  have hnc : NormalizerCondition ↥T := Group.normalizerCondition_of_isNilpotent
  set P' : Subgroup ↥T := P.subgroupOf T with hP'
  have hP'ne : P' ≠ ⊤ := by
    rw [hP']
    intro h
    exact hne (le_antisymm hPT (Subgroup.subgroupOf_eq_top.mp h))
  have hP'lt : P' < ⊤ := lt_of_le_of_ne le_top hP'ne
  have hNlt : P' < Subgroup.normalizer P' := hnc P' hP'lt
  obtain ⟨g', hg'N, hg'P⟩ : ∃ x : ↥T, x ∈ Subgroup.normalizer P' ∧ x ∉ P' := by
    by_contra hcon
    push Not at hcon
    exact hNlt.2 hcon
  obtain ⟨m, hm⟩ := hT.exists_orderOf_eq_pow g'
  have hex : ∃ k : ℕ, g' ^ 2 ^ k ∈ P' :=
    ⟨m, by rw [← hm, pow_orderOf_eq_one]; exact P'.one_mem⟩
  set k := Nat.find hex with hk
  have hkP : g' ^ 2 ^ k ∈ P' := by
    rw [hk]
    exact Nat.find_spec hex
  have hkmin : ∀ j < k, g' ^ 2 ^ j ∉ P' := by
    intro j hj
    rw [hk] at hj
    exact Nat.find_min hex hj
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso
      rw [h0, pow_zero, pow_one] at hkP
      exact hg'P hkP
    · exact hpos
  set h : ↥T := g' ^ 2 ^ (k - 1) with hh
  have hN : h ∈ Subgroup.normalizer P' := by
    rw [hh]
    exact pow_mem hg'N _
  have hPn : h ∉ P' := by
    intro hh'
    have hlt : k - 1 < k := by omega
    exact hkmin (k - 1) hlt (hh ▸ hh')
  have hsq : h * h ∈ P' := by
    have harith : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    have hh2 : h * h = g' ^ 2 ^ k := by
      rw [hh, ← pow_two, ← pow_mul, harith]
    rw [hh2]
    exact hkP
  refine ⟨(h : G), h.2, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have hxT : x ∈ T := hPT hx
      have hx' : (⟨x, hxT⟩ : ↥T) ∈ P' := Subgroup.mem_subgroupOf.mpr hx
      exact Subgroup.mem_subgroupOf.mp ((Subgroup.mem_normalizer_iff.mp hN ⟨x, hxT⟩).mp hx')
    · intro hx
      have hxT : x ∈ T := by
        have hxeq : x = (h : G)⁻¹ * ((h : G) * x * (h : G)⁻¹) * (h : G) := by group
        rw [hxeq]
        exact T.mul_mem (T.mul_mem (T.inv_mem h.2) (hPT hx)) h.2
      have hmem' : h * ⟨x, hxT⟩ * h⁻¹ ∈ P' := by
        rw [Subgroup.mem_subgroupOf]
        simpa using hx
      exact Subgroup.mem_subgroupOf.mp ((Subgroup.mem_normalizer_iff.mp hN ⟨x, hxT⟩).mpr hmem')
  · intro hx
    exact hPn (Subgroup.mem_subgroupOf.mpr hx)
  · simpa using Subgroup.mem_subgroupOf.mp hsq

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem exists_involution_of_isPGroup {T : Subgroup G} (hT2 : IsPGroup 2 T) (hT : T ≠ ⊥) :
    ∃ t ∈ T, t ≠ 1 ∧ t * t = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Nat.card T := by
    rcases hT2.card_eq_or_dvd with h | h
    · exact absurd ((Subgroup.card_eq_one).1 h) hT
    · exact h
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have ht' : orderOf (t : G) = 2 := by rw [Subgroup.orderOf_coe, ht]
  refine ⟨t, t.2, fun h => ?_, ?_⟩
  · rw [h, orderOf_one] at ht'
    exact absurd ht' (by norm_num)
  · rw [← pow_two, ← ht']
    exact pow_orderOf_eq_one _

theorem exists_mem_normalizer_not_mem_of_lt' {P K : Subgroup G} (hP : IsPGroup 2 P) (hKP : K < P) :
    ∃ y ∈ P, y ∈ Subgroup.normalizer (K : Set G) ∧ y ∉ K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let KP : Subgroup P := K.subgroupOf P
  have hne : KP ≠ ⊤ := by
    intro htop
    obtain ⟨z, hzP, hzK⟩ := exists_mem_notMem_of_lt hKP
    have : (⟨z, hzP⟩ : P) ∈ KP := by rw [htop]; trivial
    exact hzK (Subgroup.mem_subgroupOf.mp this)
  have hlt : KP < ⊤ := lt_top_iff_ne_top.2 hne
  have : Group.IsNilpotent P := hP.isNilpotent
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent (G := P)
  have hlt' : KP < Subgroup.normalizer (KP : Set P) := hnc KP hlt
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt hlt'
  refine ⟨x, x.2, ?_, fun h => hxnot (Subgroup.mem_subgroupOf.mpr h)⟩
  have hxsub : x ∈ (Subgroup.normalizer (K : Set G)).subgroupOf P := by
    rw [Subgroup.subgroupOf_normalizer_eq (show K ≤ P from hKP.le)]
    exact hxN
  exact Subgroup.mem_subgroupOf.mp hxsub

theorem exists_ne_one_forall_conj_eq {V T : Subgroup G} (hV : IsPGroup 2 V) (hVne : V ≠ ⊥)
    (hT : IsPGroup 2 T) (hTV : T ≤ normalizer (V : Set G)) :
    ∃ v ∈ V, v ≠ 1 ∧ ∀ t ∈ T, t * v * t⁻¹ = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial V := (Subgroup.nontrivial_iff_ne_bot V).2 hVne
  let φ : ↥T →* MulAut ↥V := V.normalizerMonoidHom.comp (Subgroup.inclusion hTV)
  let : MulAction ↥T ↥V := MulAction.compHom ↥V φ
  have hdvd : 2 ∣ Nat.card V := by
    obtain ⟨n, hn0, hn⟩ := hV.nontrivial_iff_card.1 inferInstance
    rw [hn]
    exact dvd_pow_self 2 hn0.ne'
  have h1 : (1 : ↥V) ∈ MulAction.fixedPoints ↥T ↥V := fun t => map_one (φ t)
  obtain ⟨b, hb, hb1⟩ := hT.exists_fixed_point_of_prime_dvd_card_of_fixed_point ↥V hdvd h1
  refine ⟨b, b.2, fun h => hb1 (Subtype.ext h.symm), fun t ht => ?_⟩
  have := hb ⟨t, ht⟩
  exact congrArg Subtype.val this

omit [Finite G] in
theorem isPGroup_zpowers_of_two {v : G} (hv : orderOf v = 2) : IsPGroup 2 ↥(zpowers v) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hv, pow_one])

theorem out1517_of_bar_aux_not_dvd_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {U : Subgroup G}
    (hU : IsPGroup 2 U) : ¬ p ∣ Nat.card U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hU
  intro h
  rw [hk] at h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

theorem t6_sylow_max {K T Q : Subgroup G} (hT : IsPGroup 2 ↥T) (hTidx : ¬ 2 ∣ T.relIndex K)
    (hQ : IsPGroup 2 ↥Q) (hQK : Q ≤ K) (hTQ : T ≤ Q) : Q = T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := Subgroup.relIndex_mul_relIndex T Q K hTQ hQK
  have hodd : ¬ 2 ∣ T.relIndex Q := fun hd => hTidx (hd.trans (hmul ▸ dvd_mul_right _ _))
  have hcard : T.relIndex Q * Nat.card ↥T = Nat.card ↥Q := by
    have := Subgroup.relIndex_mul_card T Q
    rwa [inf_eq_left.2 hTQ] at this
  obtain ⟨a, ha⟩ := hQ.exists_card_eq
  obtain ⟨b, hb⟩ := hT.exists_card_eq
  rw [ha, hb] at hcard
  have hdvd : T.relIndex Q ∣ 2 ^ a := ⟨_, by rw [← hcard]⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hi0 : i = 0 := by
    by_contra hne
    apply hodd
    rw [hi]
    exact dvd_pow_self 2 hne
  rw [hi0, pow_zero] at hi
  have : Q ≤ T := Subgroup.relIndex_eq_one.1 hi
  exact le_antisymm this hTQ

omit [Finite G] in
theorem uc22mc_isPGroup_of_le_sup {N T Y : Subgroup G} (hTN : T ≤ normalizer (N : Set G))
    (hT : IsPGroup 2 ↥T) (hYS : Y ≤ N ⊔ T) (hYN : IsPGroup 2 ↥(Y ⊓ N)) : IsPGroup 2 ↥Y := by
  intro y
  have hNS : (N.subgroupOf (N ⊔ T)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
      (sup_le Subgroup.le_normalizer hTN)
  have hyS : (y : G) ∈ N ⊔ T := hYS y.2
  have hyS' : (⟨y, hyS⟩ : ↥(N ⊔ T)) ∈ N.subgroupOf (N ⊔ T) ⊔ T.subgroupOf (N ⊔ T) := by
    rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]
    exact Subgroup.mem_top _
  obtain ⟨n, hn, t, ht, hnt⟩ := (Subgroup.mem_sup_of_normal_left
    (s := N.subgroupOf (N ⊔ T)) (t := T.subgroupOf (N ⊔ T))).1 hyS'
  obtain ⟨l, hl⟩ := hT ⟨(t : G), Subgroup.mem_subgroupOf.mp ht⟩
  have hl' : t ^ 2 ^ l = 1 := Subtype.ext (by simpa using congrArg Subtype.val hl)
  set π := QuotientGroup.mk' (N.subgroupOf (N ⊔ T)) with hπ
  have hn1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
  have hπy : π ⟨y, hyS⟩ = π t := by
    rw [← hnt, map_mul, hn1, one_mul]
  have hpow : π (⟨y, hyS⟩ ^ 2 ^ l) = 1 := by rw [map_pow, hπy, ← map_pow, hl', map_one]
  have hmemN : ((⟨y, hyS⟩ : ↥(N ⊔ T)) ^ 2 ^ l : ↥(N ⊔ T)) ∈ N.subgroupOf (N ⊔ T) :=
    (QuotientGroup.eq_one_iff _).mp hpow
  have hyN : (y : G) ^ 2 ^ l ∈ N := by
    have := Subgroup.mem_subgroupOf.mp hmemN
    simpa using this
  obtain ⟨m, hm⟩ := hYN ⟨(y : G) ^ 2 ^ l, Y.pow_mem y.2 _, hyN⟩
  have hm' : ((y : G) ^ 2 ^ l) ^ 2 ^ m = 1 := by simpa using congrArg Subtype.val hm
  refine ⟨l + m, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, pow_add, pow_mul, hm', Subgroup.coe_one]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
theorem exists_pow_sq_eq_one_ne_one {T : Subgroup G} (hT : IsPGroup 2 T) {t : G} (ht : t ∈ T)
    (ht1 : t ≠ 1) : ∃ n : ℕ, (t ^ n) ^ 2 = 1 ∧ t ^ n ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hT.exists_orderOf_eq_pow (⟨t, ht⟩ : T)
  rw [Subgroup.orderOf_mk] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact ht1 (orderOf_eq_one_iff.1 (by simpa using hk))
  refine ⟨2 ^ (k - 1), ?_, ?_⟩
  · rw [← pow_mul, ← pow_succ]
    have : k - 1 + 1 = k := by omega
    rw [this, ← hk]
    exact pow_orderOf_eq_one t
  · intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hk] at this
    have h2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 this
    omega

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K]

theorem exists_fixed_mem_coset_of_odd {E N : Subgroup K} (hE : IsPGroup 2 ↥E)
    (hN : Odd (Nat.card ↥N)) (hEN : ∀ e ∈ E, ∀ n ∈ N, e * n * e⁻¹ ∈ N) {x : K}
    (hx : ∀ e ∈ E, x⁻¹ * (e * x * e⁻¹) ∈ N) :
    ∃ n ∈ N, ∀ e ∈ E, e * (x * n) * e⁻¹ = x * n := by
  classical
  set 𝒞 : Set K := {c | x⁻¹ * c ∈ N} with h𝒞
  have hmem : ∀ e ∈ E, ∀ c ∈ 𝒞, e * c * e⁻¹ ∈ 𝒞 := by
    intro e he c hc
    show x⁻¹ * (e * c * e⁻¹) ∈ N
    have h1 : x⁻¹ * (e * c * e⁻¹) = (x⁻¹ * (e * x * e⁻¹)) * (e * (x⁻¹ * c) * e⁻¹) := by group
    rw [h1]
    exact N.mul_mem (hx e he) (hEN e he _ hc)
  let inst : MulAction ↥E ↥𝒞 :=
    { smul := fun e c => ⟨(e : K) * c * (e : K)⁻¹, hmem e e.2 c c.2⟩
      one_smul := fun c => Subtype.ext (by
        change (1 : K) * (c : K) * (1 : K)⁻¹ = c
        group)
      mul_smul := fun e e' c => Subtype.ext (by
        change ((e * e' : ↥E) : K) * (c : K) * ((e * e' : ↥E) : K)⁻¹ =
          (e : K) * ((e' : K) * (c : K) * (e' : K)⁻¹) * (e : K)⁻¹
        simp only [Subgroup.coe_mul]
        group) }
  have hcard : Nat.card ↥𝒞 = Nat.card ↥N := by
    refine Nat.card_congr ⟨fun c => ⟨x⁻¹ * c, c.2⟩, fun n => ⟨x * n, ?_⟩, ?_, ?_⟩
    · show x⁻¹ * (x * (n : K)) ∈ N
      simp
    · intro c
      apply Subtype.ext
      simp
    · intro n
      apply Subtype.ext
      simp
  have hodd : ¬ 2 ∣ Nat.card ↥𝒞 := by
    rw [hcard]
    exact fun h => (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr h)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨c, hc⟩, hfix⟩ := hE.nonempty_fixed_point_of_prime_not_dvd_card (↥𝒞) hodd
  refine ⟨x⁻¹ * c, hc, fun e he => ?_⟩
  have h1 : (e : K) * c * (e : K)⁻¹ = c := congrArg Subtype.val (hfix ⟨e, he⟩)
  have h2 : x * (x⁻¹ * c) = c := by group
  rw [h2]
  exact h1

end

section

open scoped commutatorElement
open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem uc22p22f_normalizer_grows {q : ℕ} [Fact q.Prime] {W E : Subgroup G}
    (hW : IsPGroup q ↥W) (hEW : E ≤ W) (hne : ¬ W ≤ E) :
    ∃ x ∈ W, x ∈ normalizer (E : Set G) ∧ x ∉ E := by
  have : Group.IsNilpotent ↥W := hW.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := ↥W)
  have hlt : E.subgroupOf W < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, Subgroup.subgroupOf_eq_top]
    exact hne
  have h := hnc _ hlt
  rw [← Subgroup.subgroupOf_normalizer_eq hEW] at h
  obtain ⟨x, hx1, hx2⟩ := _root_.exists_mem_notMem_of_lt h
  exact ⟨x.1, x.2, Subgroup.mem_subgroupOf.1 hx1, fun hx => hx2 (Subgroup.mem_subgroupOf.2 hx)⟩

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem exists_central_of_normalizes [Finite G] {S K : Subgroup G} (hS : IsPGroup 2 S)
    (hKS : K ≤ S) (hK1 : K ≠ ⊥) (hSN : S ≤ Subgroup.normalizer (K : Set G)) :
    ∃ k ∈ K, k ≠ 1 ∧ ∀ s ∈ S, k * s = s * k := by
  have hnorm : (K.subgroupOf S).Normal :=
    ⟨fun x hx g => (Subgroup.mem_normalizer_iff.1 (hSN g.2) x).1 hx⟩
  have hne : K.subgroupOf S ≠ ⊥ := by
    intro h
    apply hK1
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hKS hx⟩ : S) ∈ K.subgroupOf S := hx
    rw [h, Subgroup.mem_bot] at this
    exact (Subgroup.mem_bot).2 (congrArg Subtype.val this)
  have : Group.IsNilpotent S := hS.isNilpotent
  obtain ⟨⟨u, huK, huZ⟩, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  exact ⟨u, huK, fun h => hu1 (Subtype.ext (Subtype.ext h)), fun s hs =>
    (congrArg Subtype.val (Subgroup.mem_center_iff.1 huZ ⟨s, hs⟩)).symm⟩

theorem not_two_dvd_of_three [Finite G] {R : Subgroup G} (hR : IsPGroup 3 R) :
    ¬ 2 ∣ Nat.card R := by
  obtain ⟨k, hk⟩ := hR.exists_card_eq
  rw [hk]
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  omega

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem eq_one_of_sq_of_isPGroup {N : Subgroup G} (hN : IsPGroup 3 N) {g : G} (hg : g ∈ N)
    (h2 : g * g = 1) : g = 1 := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hN) ⟨g, hg⟩
  have hdvd : orderOf (⟨g, hg⟩ : N) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simp [pow_two, h2]))
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    rcases k with _ | k
    · rfl
    · exfalso
      have : 3 ∣ 2 := (dvd_pow_self 3 (by omega)).trans hdvd
      omega
  rw [hk0, pow_zero, orderOf_eq_one_iff] at hk
  exact congrArg Subtype.val hk

theorem noTwoQuotient_of_perfect [Finite G] {X : Subgroup G} (hperf : ⁅X, X⁆ = X)
    (N : Subgroup X) [N.Normal] (h : IsPGroup 2 (↥X ⧸ N)) : N = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hNt
  have : Nontrivial (↥X ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNt
  have : Group.IsPerfect ↥X := Subgroup.isPerfect_iff.mpr hperf
  exact Group.IsPerfect.not_isNilpotent (↥X ⧸ N) h.isNilpotent

theorem pow_two_mem_of_sup {K R : Subgroup G}
    (hRK : R ≤ Subgroup.normalizer (K : Set G)) (hR : IsPGroup 2 R) {g : G} (hg : g ∈ K ⊔ R) :
    ∃ m : ℕ, g ^ (2 ^ m) ∈ K := by
  have hg' : g ∈ ((K ⊔ R : Subgroup G) : Set G) := hg
  rw [Subgroup.coe_mul_of_right_le_normalizer_left K R hRK] at hg'
  obtain ⟨k, hk, r, hr, rfl⟩ := hg'
  obtain ⟨m, hm⟩ := hR ⟨r, hr⟩
  have hrm : r ^ (2 ^ m) = 1 := by simpa using congrArg Subtype.val hm
  have key : ∀ j : ℕ, ∃ k' ∈ K, (k * r) ^ j = k' * r ^ j := by
    intro j
    induction j with
    | zero => exact ⟨1, K.one_mem, by simp⟩
    | succ j ih =>
      obtain ⟨k', hk', hj⟩ := ih
      refine ⟨k' * (r ^ j * k * (r ^ j)⁻¹), K.mul_mem hk' ?_, ?_⟩
      · exact (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ (hRK hr) j) k).mp hk
      · rw [pow_succ, hj, pow_succ]
        group
  obtain ⟨k', hk', hj⟩ := key (2 ^ m)
  exact ⟨m, by rw [hj, hrm, mul_one]; exact hk'⟩

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem commutator_lt_self {T V : Subgroup G} (hT : IsPGroup 2 T) (hVT : V ≤ T)
    (hTV : T ≤ Subgroup.normalizer (V : Set G)) (hV : V ≠ ⊥) : ⁅V, T⁆ < V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine lt_of_le_of_ne (Subgroup.le_normalizer_iff_commutator_le_left.1 hTV) fun h => hV ?_
  have hnil : Group.IsNilpotent T := hT.isNilpotent
  obtain ⟨m, hm⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries T).mp hnil
  have key : ∀ k, V ≤ T.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact hVT
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, ← h]
      exact Subgroup.commutator_mono ih le_rfl
  rw [eq_bot_iff, ← hm]
  exact key m

theorem coprime_three_of_isPGroup_two {V : Subgroup G} (hV : IsPGroup 2 V) :
    Nat.Coprime 3 (Nat.card V) := by
  obtain ⟨k, hk⟩ := hV.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_right k (by norm_num)

theorem exists_involution_of_ne_bot {K : Subgroup G} (hK : IsPGroup 2 K) (hK1 : K ≠ ⊥) :
    ∃ t ∈ K, t ≠ 1 ∧ t ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hK.exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hK1 (Subgroup.card_eq_one.mp (by simpa using hk))
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 (hk ▸ dvd_pow_self 2 hk0)
  refine ⟨x, x.2, fun h => ?_, ?_⟩
  · have h1 : x = 1 := Subtype.ext h
    rw [h1, orderOf_one] at hx
    exact absurd hx (by norm_num)
  · have := pow_orderOf_eq_one x
    rw [hx] at this
    simpa using congrArg Subtype.val this

set_option linter.unusedSectionVars false in
theorem exists_two_pow_eq_one {K : Subgroup G} (hK : IsPGroup 2 K) {k : G} (hk : k ∈ K) : ∃ a : ℕ, k ^ 2 ^ a = 1 := by
  obtain ⟨a, ha⟩ := hK ⟨k, hk⟩
  exact ⟨a, by simpa using congrArg Subtype.val ha⟩

set_option linter.unusedSectionVars false in
theorem isPGroup_zpowers_conj {y : G} (hy : IsPGroup 2 (Subgroup.zpowers y)) (g : G) :
    IsPGroup 2 (Subgroup.zpowers (g * y * g⁻¹)) := by
  obtain ⟨k, hk⟩ := hy ⟨y, Subgroup.mem_zpowers y⟩
  have hk' : y ^ (2 ^ k) = 1 := by simpa using congrArg Subtype.val hk
  have hc : (g * y * g⁻¹) ^ (2 ^ k) = 1 := by rw [conj_pow, hk']; group
  intro w
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp w.2
  refine ⟨k, Subtype.ext ?_⟩
  show (w : G) ^ (2 ^ k) = 1
  rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]

theorem le_of_inf_normalizer_le {P Q : Subgroup G} (hP : IsPGroup 2 P) (hQ : IsPGroup 2 Q)
    (hQP : Q ≤ Subgroup.normalizer (P : Set G))
    (hS : P ⊓ Subgroup.normalizer (Q : Set G) ≤ Q) : P ≤ Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set T : Subgroup G := Q ⊔ P with hT
  have hTp : IsPGroup 2 T := IsPGroup.to_sup_of_normal_right' hQ hP hQP
  have hnil : Group.IsNilpotent ↥T := hTp.isNilpotent
  have hcond := Group.normalizerCondition_of_isNilpotent (G := ↥T)
  set Q' : Subgroup ↥T := Q.subgroupOf T with hQ'
  have hself : Subgroup.normalizer (Q' : Set ↥T) = Q' := by
    refine le_antisymm (fun t ht => ?_) Subgroup.le_normalizer
    have htQ : (t : G) ∈ Subgroup.normalizer (Q : Set G) := by
      refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨fun hg => ?_, fun hg => ?_⟩
      · have hgT : g ∈ T := Subgroup.mem_sup_left hg
        have := (Subgroup.mem_normalizer_iff.mp ht ⟨g, hgT⟩).mp
          (Subgroup.mem_subgroupOf.mpr hg)
        exact Subgroup.mem_subgroupOf.mp this
      · have hgT : g ∈ T := by
          have h1 : (t : G)⁻¹ * ((t : G) * g * (t : G)⁻¹) * (t : G) ∈ T :=
            T.mul_mem (T.mul_mem (T.inv_mem t.2) (Subgroup.mem_sup_left hg)) t.2
          simpa [mul_assoc] using h1
        have := (Subgroup.mem_normalizer_iff.mp ht ⟨g, hgT⟩).mpr
          (Subgroup.mem_subgroupOf.mpr hg)
        exact Subgroup.mem_subgroupOf.mp this
    have htT : (t : G) ∈ ((Q ⊔ P : Subgroup G) : Set G) := t.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right Q P hQP] at htT
    obtain ⟨q, hq, a, ha, hqa⟩ := htT
    have haN : a ∈ Subgroup.normalizer (Q : Set G) := by
      have : a = q⁻¹ * t := by rw [← hqa]; group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_normalizer hq)) htQ
    have haQ := hS ⟨ha, haN⟩
    exact Subgroup.mem_subgroupOf.mpr (hqa ▸ Q.mul_mem hq haQ)
  have htop := (normalizerCondition_iff_only_full_group_self_normalizing.mp hcond) Q' hself
  intro a ha
  have : (⟨a, Subgroup.mem_sup_right ha⟩ : ↥T) ∈ Q' := htop ▸ Subgroup.mem_top _
  exact Subgroup.mem_subgroupOf.mp this

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {T : Subgroup G} [Finite G]

theorem commutator_lt_of_pGroup {p : ℕ} [Fact p.Prime] {T P : Subgroup G} (hP : IsPGroup p P)
    (hTP : T ≤ P) (hPN : P ≤ Subgroup.normalizer (T : Set G)) (hT : T ≠ ⊥) : ⁅T, P⁆ < T := by
  have hle : ⁅T, P⁆ ≤ T := (Subgroup.le_normalizer_iff_commutator_le_left).mp hPN
  refine lt_of_le_of_ne hle fun heq => hT ?_
  have hnil : Group.IsNilpotent ↥P := hP.isNilpotent
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries P).mp hnil
  have key : ∀ k, T ≤ P.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact hTP
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      calc T = ⁅T, P⁆ := heq.symm
        _ ≤ ⁅P.lowerCentralSeries k, P⁆ := Subgroup.commutator_mono ih le_rfl
  rw [eq_bot_iff, ← hn]
  exact key n

end

section

open scoped commutatorElement
variable {Q : Type} [Group Q]

theorem isPGroup_two_of_sq {B : Subgroup Q} (hBsq : ∀ x ∈ B, x * x = 1) : IsPGroup 2 B :=
  fun g => ⟨1, Subtype.ext (by simpa [sq] using hBsq g g.2)⟩

end

section

open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem pow_mem_of_sup {E B₀ : Subgroup Q} (hEn : E.Normal) (hEB : E ⊔ B₀ = ⊤)
    (hB₀ : IsPGroup 2 B₀) (x : Q) : ∃ k : ℕ, x ^ 2 ^ k ∈ E := by
  have hx : x ∈ E ⊔ B₀ := hEB ▸ Subgroup.mem_top x
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  obtain ⟨k, hk⟩ := hB₀ ⟨z, hz⟩
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff y).mpr hy, one_mul, ← QuotientGroup.mk_pow,
    show z ^ 2 ^ k = 1 by simpa using congrArg Subtype.val hk, QuotientGroup.mk_one]

end

section

open scoped commutatorElement
variable {S : Type*} [Group S]

theorem prime_mul_card_le_of_lt [Finite S] {p : ℕ} [Fact p.Prime] {H K : Subgroup S}
    (hK : IsPGroup p K) (hHK : H < K) : p * Nat.card H ≤ Nat.card K := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hK
  have hdvd : Nat.card H ∣ p ^ m := hm ▸ Subgroup.card_dvd_of_le hHK.le
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hjm : j < m := by
    refine lt_of_le_of_ne hj fun hjm => hHK.ne (Subgroup.eq_of_le_of_card_ge hHK.le ?_)
    rw [hm, hjeq, hjm]
  rw [hm, hjeq, ← pow_succ']
  exact Nat.pow_le_pow_right hp.pos hjm

end

section

open scoped commutatorElement
variable {Y : Type} [Group Y]

theorem odd_mem_of_mem_sup_normalizer [Finite Y] {K Q : Subgroup Y} (hQ : IsPGroup 2 ↥Q)
    (hQK : Q ≤ Subgroup.normalizer (K : Set Y)) {x : Y} (hx : x ∈ K ⊔ Q)
    (hxo : Odd (orderOf x)) : x ∈ K := by
  have hx' : x ∈ ((K ⊔ Q : Subgroup Y) : Set Y) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left K Q hQK] at hx'
  obtain ⟨k, hk, q, hq, rfl⟩ := hx'
  have hpow : ∀ n : ℕ, ∃ k' ∈ K, (k * q) ^ n = k' * q ^ n := by
    intro n
    induction n with
    | zero => exact ⟨1, K.one_mem, by rw [pow_zero, pow_zero, mul_one]⟩
    | succ n ih =>
      obtain ⟨k', hk', he⟩ := ih
      refine ⟨k' * (q ^ n * k * (q ^ n)⁻¹), K.mul_mem hk' ?_, ?_⟩
      · exact (Subgroup.mem_normalizer_iff.mp (hQK (Q.pow_mem hq n)) k).mp hk
      · rw [pow_succ, he, pow_succ]
        group
  obtain ⟨k', hk', he⟩ := hpow (orderOf (k * q))
  rw [pow_orderOf_eq_one] at he
  have hqK : q ^ orderOf (k * q) ∈ K := by
    rw [eq_inv_of_mul_eq_one_right he.symm]
    exact K.inv_mem hk'
  obtain ⟨a, ha⟩ := hQ ⟨q, hq⟩
  have hqa : orderOf q ∣ 2 ^ a :=
    orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val ha)
  have hcop : (orderOf (k * q)).Coprime (orderOf q) :=
    (Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hxo)).coprime_dvd_right hqa
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have hq' : q ∈ K := hm ▸ K.pow_mem hqK m
  exact K.mul_mem hk hq'

end

section

open scoped commutatorElement
variable {Γ : Type} [Group Γ] [Finite Γ]

theorem isPGroup_two_of_odd_eq_one {D : Subgroup Γ} (h : ∀ x ∈ D, Odd (orderOf x) → x = 1) :
    IsPGroup 2 ↥D := by
  intro x
  obtain ⟨a, m, hm, hdec⟩ := Nat.exists_eq_two_pow_mul_odd (n := orderOf (x : Γ))
    (orderOf_pos _).ne'
  refine ⟨a, ?_⟩
  have hy : ((x : Γ) ^ 2 ^ a) ∈ D := D.pow_mem x.2 _
  have hord : orderOf ((x : Γ) ^ 2 ^ a) = m := by
    rw [orderOf_pow_of_dvd (pow_ne_zero a two_ne_zero) ⟨m, hdec⟩, hdec,
      Nat.mul_div_cancel_left _ (pow_pos two_pos a)]
  exact Subtype.ext (h _ hy (hord ▸ hm))

end

section

open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G]

theorem eq_bot_of_perfect_two {K : Subgroup G} (hK : ⁅K, K⁆ = K)
    (h2 : IsPGroup 2 ↥K) : K = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  have : Nontrivial ↥K := (Subgroup.nontrivial_iff_ne_bot K).2 hne
  have : Group.IsPerfect ↥K := Subgroup.isPerfect_iff.mpr hK
  exact Group.IsPerfect.not_isNilpotent ↥K h2.isNilpotent

end

section

open scoped commutatorElement MatrixGroups
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem inf_eq_bot_of_isPGroup_two {S K : Subgroup G} (hS : IsPGroup 2 S) (hK : Odd (Nat.card K)) :
    S ⊓ K = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases (hS.to_le (inf_le_left : S ⊓ K ≤ S)).card_eq_or_dvd with h | h
  · exact card_eq_one.mp h
  · exact absurd (h.trans (card_dvd_of_le inf_le_right)) hK.not_two_dvd_nat

end

section

open scoped commutatorElement MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isPGroup_zpowers_of_orderOf_four {x : G} (h4 : orderOf x = 4) :
    IsPGroup 2 ↥(Subgroup.zpowers x) :=
  IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, h4]; norm_num)

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem ggNot_dvd_card_of_isPGroup_two [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {S : Subgroup G} (hS : IsPGroup 2 S) : ¬ p ∣ Nat.card S := by
  intro hdvd
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hS
  rw [hn] at hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem eq_bot_of_commutator_eq_self {K S : Subgroup G} (hK : IsPGroup 2 K) (hSK : S ≤ K)
    (h : ⁅S, K⁆ = S) : S = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent K := hK.isNilpotent
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries K).1 hnil
  have hle : ∀ m : ℕ, S ≤ K.lowerCentralSeries m := by
    intro m
    induction m with
    | zero => exact hSK
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      calc S = ⁅S, K⁆ := h.symm
        _ ≤ ⁅K.lowerCentralSeries m, K⁆ := Subgroup.commutator_mono ih le_rfl
  exact le_bot_iff.1 (hn ▸ hle n)

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

theorem normalizer_ne_top_of_simple [IsSimpleGroup X] (hnonab : ∃ u v : X, u * v ≠ v * u)
    {A : Subgroup X} (hA1 : A ≠ ⊥) (hA : IsPGroup 2 A) : normalizer (A : Set X) ≠ ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro htop
  have hAn : A.Normal := normalizer_eq_top_iff.mp htop
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal A with h | h
  · exact hA1 h
  · obtain ⟨u, v, huv⟩ := hnonab
    have hX : IsPGroup 2 X := by
      rw [h] at hA
      exact hA.of_equiv Subgroup.topEquiv
    have : Nontrivial X := ⟨⟨u * v, v * u, huv⟩⟩
    have hZ := hX.bot_lt_center
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center X) with hc | hc
    · exact (ne_of_gt hZ) hc
    · exact huv ((mem_center_iff.mp (hc ▸ mem_top v : v ∈ center X)) u)

end

section

open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_of_isPGroup_two_three {A B : Subgroup G} (hA : IsPGroup 2 ↥A) (hB : IsPGroup 3 ↥B)
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) : x = 1 := by
  obtain ⟨j, hj⟩ := hA ⟨x, hxA⟩
  obtain ⟨i, hi⟩ := hB ⟨x, hxB⟩
  have hj' : x ^ 2 ^ j = 1 := by simpa using congrArg Subtype.val hj
  have hi' : x ^ 3 ^ i = 1 := by simpa using congrArg Subtype.val hi
  have hcop : Nat.Coprime (2 ^ j) (3 ^ i) := Nat.Coprime.pow j i (by norm_num)
  have := pow_gcd_eq_one.2 ⟨hj', hi'⟩
  rwa [hcop.gcd_eq_one, pow_one] at this

omit [Finite G] in
theorem eq_one_of_mem_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {Q V : Subgroup G}
    (hQ : IsPGroup p Q) (hV : ¬ p ∣ Nat.card V) {x : G} (hxQ : x ∈ Q) (hxV : x ∈ V) :
    x = 1 := by
  obtain ⟨k, hk⟩ := hQ ⟨x, hxQ⟩
  have hk' : x ^ p ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk')
  have hdvd : orderOf x ∣ Nat.card V := Subgroup.orderOf_dvd_natCard V hxV
  rcases j with _ | j
  · rw [pow_zero, orderOf_eq_one_iff] at hj
    exact hj
  · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero j)).trans (hj ▸ hdvd)) hV

end

section

variable {A : Type*} {B : Type*} [Group A] [Group B]

theorem isPGroup_map_iff {p : ℕ} (ι : A →* B) (hι : Function.Injective ι) (S : Subgroup A) :
    IsPGroup p ↥(S.map ι) ↔ IsPGroup p ↥S :=
  ⟨fun h => h.of_equiv (S.equivMapOfInjective ι hι).symm,
    fun h => h.of_equiv (S.equivMapOfInjective ι hι)⟩

end

section

variable {E : Type} [Group E]

theorem eq_one_of_odd_of_mem_pGroup [Finite E] {P : Subgroup E} (hP : IsPGroup 2 P) {x : E}
    (hx : x ∈ P) (hodd : Odd (orderOf x)) : x = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hdvd := orderOf_dvd_of_pow_eq_one hk'
  have hcop : Nat.Coprime (orderOf x) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hcop hdvd)

end

section

variable {G : Type*} [Group G]

theorem exists_pow_mem {K S : Subgroup G} (hS : IsPGroup 2 S)
    (hSK : S ≤ Subgroup.normalizer (K : Set G)) {c : G} (hc : c ∈ K ⊔ S) :
    ∃ n : ℕ, c ^ 2 ^ n ∈ K := by
  have h : c ∈ (↑(K ⊔ S) : Set G) := hc
  rw [Subgroup.coe_mul_of_right_le_normalizer_left K S hSK] at h
  obtain ⟨k, hk, s, hs, rfl⟩ := h
  obtain ⟨n, hn⟩ := hS ⟨s, hs⟩
  have hsn : s ^ 2 ^ n = 1 := by simpa using congrArg Subtype.val hn
  have key : ∀ m : ℕ, ∃ k' ∈ K, (k * s) ^ m = k' * s ^ m := by
    intro m
    induction m with
    | zero => exact ⟨1, K.one_mem, by simp⟩
    | succ m ih =>
      obtain ⟨k', hk', h'⟩ := ih
      refine ⟨k' * (s ^ m * k * (s ^ m)⁻¹), ?_, ?_⟩
      · refine K.mul_mem hk' ?_
        have : s ^ m ∈ Subgroup.normalizer (K : Set G) := Subgroup.pow_mem _ (hSK hs) m
        exact (Subgroup.mem_normalizer_iff.mp this k).mp hk
      · rw [pow_succ, h', pow_succ]
        group
  obtain ⟨k', hk', h'⟩ := key (2 ^ n)
  exact ⟨n, by rw [h', hsn, mul_one]; exact hk'⟩

end

section

variable {G : Type*} [Group G] [Finite G]

theorem exists_ne_one_mem_centralizer_of_two_dvd {S V : Subgroup G} (hS : IsPGroup 2 S)
    (hSV : S ≤ Subgroup.normalizer (V : Set G)) (hV : 2 ∣ Nat.card V) :
    ∃ v ∈ V, v ≠ 1 ∧ v ∈ Subgroup.centralizer (S : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MulAction S V :=
    { smul := fun s v => ⟨(s : G) * v * (s : G)⁻¹,
        (Subgroup.mem_normalizer_iff.mp (hSV s.2) v).mp v.2⟩
      one_smul := fun v => Subtype.ext (by
        change ((1 : S) : G) * v * ((1 : S) : G)⁻¹ = v
        simp)
      mul_smul := fun a b v => Subtype.ext (by
        change ((a * b : S) : G) * v * ((a * b : S) : G)⁻¹ =
          (a : G) * ((b : G) * v * (b : G)⁻¹) * (a : G)⁻¹
        simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]) }
  have h1 : (1 : V) ∈ MulAction.fixedPoints S V := fun s => Subtype.ext (by
    change (s : G) * 1 * (s : G)⁻¹ = 1
    simp)
  obtain ⟨v, hv, hne⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hV h1
  refine ⟨v, v.2, fun h => hne (Subtype.ext h.symm), ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  have h : (s : G) * v * s⁻¹ = v := congrArg Subtype.val (hv ⟨s, hs⟩)
  exact mul_inv_eq_iff_eq_mul.mp h

set_option linter.unusedSectionVars false in
theorem fi_three_mul_le (hG : IsPGroup 3 G) {H H' : Subgroup G} (hle : H ≤ H') (hne : H ≠ H') :
    3 * Nat.card H ≤ Nat.card H' := by
  obtain ⟨a, ha⟩ := (hG.to_subgroup H).exists_card_eq
  obtain ⟨b, hb⟩ := (hG.to_subgroup H').exists_card_eq
  have hd : Nat.card H ∣ Nat.card H' := Subgroup.card_dvd_of_le hle
  rw [ha, hb] at hd
  have hab : a ≤ b := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hd
  have hne' : a ≠ b := by
    rintro rfl
    exact hne (Subgroup.eq_of_le_of_card_ge hle (by rw [ha, hb]))
  rw [ha, hb, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end

section

variable {G : Type} [Group G]

theorem eq_one_of_pow_three {Z : Subgroup G} (hZ2 : IsPGroup 2 Z) {c : G} (hc : c ∈ Z)
    (h3 : c ^ 3 = 1) : c = 1 := by
  obtain ⟨k, hk⟩ := hZ2 ⟨c, hc⟩
  have hk' : c ^ (2 ^ k) = 1 := by simpa using congrArg Subtype.val hk
  have := pow_gcd_eq_one.mpr ⟨hk', h3⟩
  rwa [(Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 2 3)).gcd_eq_one, pow_one] at this

theorem ga_isPGroup_subgroupOf {p : ℕ} {A : Subgroup G} (hA : IsPGroup p A) (K : Subgroup G) :
    IsPGroup p (A.subgroupOf K) :=
  hA.comap_subtype

theorem isPGroup_three_of_pow_three {X : Subgroup G} (hX : ∀ x ∈ X, x ^ 3 = 1) : IsPGroup 3 X :=
  fun g => ⟨1, Subtype.ext (by simpa using hX _ g.2)⟩

theorem l31_isPGroup_two_sup {A B : Subgroup G} (hA : IsPGroup 2 A) (hB : IsPGroup 2 B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : IsPGroup 2 ↥(A ⊔ B) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  hA.to_sup_of_normal_right' hB fun a ha =>
    Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (hAB a ha b hb).symm)

end

section

variable {G : Type} [Group G] [Finite G]

theorem R_isPGroup_of_no_odd {K : Subgroup G}
    (h : ∀ x ∈ K, ∀ q : ℕ, q.Prime → q ≠ 2 → orderOf x ≠ q) : IsPGroup 2 K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro q hq hqd
  by_contra hq2
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) q hqd
  exact h x x.2 q hq hq2 (by rw [← hx]; exact Subgroup.orderOf_coe x)

theorem coprime_card_of_isPGroup {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q)
    {D : Subgroup G} (hD : IsPGroup p D) : Nat.Coprime q (Nat.card D) := by
  obtain ⟨k, hk⟩ := hD.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hp.out).mpr (Ne.symm hpq))

theorem eq_bot_of_isPGroup_of_le_of_odd {P Z : Subgroup G} (hP : IsPGroup 2 P) (hPZ : P ≤ Z)
    (hZ : Odd (Nat.card Z)) : P = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp hP
  have hdvd : Nat.card P ∣ Nat.card Z := Subgroup.card_dvd_of_le hPZ
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hZ) (even_iff_two_dvd.mpr ((dvd_pow_self 2 hne).trans hdvd))
  rw [hk0, pow_zero] at hk
  exact Subgroup.card_eq_one.mp hk

omit [Finite G] in
theorem eq_one_of_pow_odd_of_isPGroup {P : Subgroup G} (hP : IsPGroup 2 P) {c : G} (hc : c ∈ P) {n : ℕ}
    (hn : Odd n) (hcn : c ^ n = 1) : c = 1 := by
  obtain ⟨e, he⟩ := hP ⟨c, hc⟩
  have he' : c ^ 2 ^ e = 1 := by simpa using congrArg Subtype.val he
  have h1 := orderOf_dvd_of_pow_eq_one hcn
  have h2 := orderOf_dvd_of_pow_eq_one he'
  have hcop : Nat.Coprime (2 ^ e) n := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hn)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2 h1))

omit [Finite G] in
theorem eq_one_of_two_odd {A B : Subgroup G} (hA : IsPGroup 2 A)
    (hB : Odd (Nat.card B)) {x : G} (hxA : x ∈ A) (hxB : x ∈ B) : x = 1 := by
  obtain ⟨a, ha⟩ := hA ⟨x, hxA⟩
  have h1 : orderOf x ∣ 2 ^ a := orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val ha)
  have h2 : orderOf x ∣ Nat.card B := by
    have := orderOf_dvd_natCard (⟨x, hxB⟩ : B)
    rwa [Subgroup.orderOf_mk] at this
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hB)) h1 h2)

theorem exists_mem_of_normal {T N : Subgroup G} (hT : IsPGroup 3 T) (hNT : N ≤ T)
    (hN : T ≤ Subgroup.normalizer (N : Set G)) (hne : N ≠ ⊥) :
    ∃ z ∈ N, z ≠ 1 ∧ z ^ 3 = 1 ∧ ∀ t ∈ T, t * z = z * t := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnil : Group.IsNilpotent T := hT.isNilpotent
  set H := N.subgroupOf T with hH
  have hHn : H.Normal := ⟨fun r hr t => by
    rw [hH, Subgroup.mem_subgroupOf] at hr ⊢
    exact (Subgroup.mem_normalizer_iff.1 (hN t.2) r).1 hr⟩
  have hH0 : H ≠ ⊥ := by
    intro h0
    apply hne
    rw [eq_bot_iff]
    intro r hr
    have : (⟨r, hNT hr⟩ : T) ∈ H := Subgroup.mem_subgroupOf.mpr hr
    rw [h0, Subgroup.mem_bot] at this
    simpa using congrArg Subtype.val this
  have hHZ := Group.IsNilpotent.inf_center_ne_bot_of_normal hH0
  have hHZp : IsPGroup 3 ↥(H ⊓ Subgroup.center T) := hT.to_subgroup _
  have : Nontrivial ↥(H ⊓ Subgroup.center T) := (Subgroup.nontrivial_iff_ne_bot _).2 hHZ
  obtain ⟨n, hn, hcard⟩ := hHZp.nontrivial_iff_card.1 inferInstance
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := ↥(H ⊓ Subgroup.center T)) 3
    (by rw [hcard]; exact dvd_pow_self 3 (by omega))
  have hwH : ((w : ↥T) : G) ∈ N := Subgroup.mem_subgroupOf.1 (Subgroup.mem_inf.1 w.2).1
  have hwZ := (Subgroup.mem_inf.1 w.2).2
  have hword : orderOf ((w : ↥T) : G) = 3 := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hw]
  refine ⟨((w : ↥T) : G), hwH, fun h => ?_, by rw [← hword]; exact pow_orderOf_eq_one _, fun t ht => ?_⟩
  · rw [h, orderOf_one] at hword
    norm_num at hword
  · exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hwZ ⟨t, ht⟩)

theorem exists_ne_one_mem_center {T Z : Subgroup G} (hT2 : IsPGroup 2 T) (hZT : Z ≤ T)
    (hZ1 : Z ≠ ⊥) (hTZ : T ≤ Subgroup.normalizer (Z : Set G)) :
    ∃ z ∈ Z, z ≠ 1 ∧ ∀ t ∈ T, t * z = z * t := by
  have hTnil : Group.IsNilpotent T := hT2.isNilpotent
  have hWn : (Z.subgroupOf T).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hZT).mpr hTZ
  have hWT' : Z.subgroupOf T ≠ ⊥ := by
    intro hbot
    apply hZ1
    rw [← Subgroup.map_subgroupOf_eq_of_le hZT, hbot, Subgroup.map_bot]
  obtain ⟨⟨w, hw⟩, hw1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hWT')
  refine ⟨(w : G), Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp hw).1,
    fun h => hw1 (Subtype.ext (Subtype.ext h)), fun t ht => ?_⟩
  have := Subgroup.mem_center_iff.mp (Subgroup.mem_inf.mp hw).2 ⟨t, ht⟩
  simpa using congrArg Subtype.val this

theorem exists_normalizer_gt {H K : Subgroup G} (hH : IsPGroup 2 H) (hKH : K ≤ H)
    (hne : K ≠ H) : ∃ y ∈ H, y ∈ Subgroup.normalizer (K : Set G) ∧ y ∉ K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥H := hH.isNilpotent
  have hnc : NormalizerCondition ↥H := Group.normalizerCondition_of_isNilpotent (G := ↥H)
  set K' : Subgroup ↥H := K.subgroupOf H with hK'
  have hlt : K' < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne (le_antisymm hKH fun x hx => ?_)
    have : (⟨x, hx⟩ : ↥H) ∈ K' := by rw [htop]; trivial
    exact this
  obtain ⟨y, hyN, hyK⟩ := exists_mem_notMem_of_lt (hnc K' hlt)
  refine ⟨y, y.2, ?_, fun hy => hyK hy⟩
  have hsub : y ∈ (Subgroup.normalizer (K : Set G)).subgroupOf H := by
    rw [Subgroup.subgroupOf_normalizer_eq hKH]
    exact hyN
  exact Subgroup.mem_subgroupOf.mp hsub

omit [Finite G] in
theorem false_of_orderOf_three_mem {P : Subgroup G} (hP : IsPGroup 2 ↥P) {z : G} (hz : z ∈ P)
    (h3 : orderOf z = 3) : False := by
  obtain ⟨n, hn⟩ := hP ⟨z, hz⟩
  have hzn : z ^ 2 ^ n = 1 := by simpa using congrArg Subtype.val hn
  have hd := orderOf_dvd_of_pow_eq_one hzn
  rw [h3] at hd
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
  omega

omit [Finite G] in
theorem isPGroup_of_le' {p : ℕ} {P H : Subgroup G} (hP : IsPGroup p ↥P) (hHP : H ≤ P) :
    IsPGroup p ↥H := fun g => by
  obtain ⟨n, hn⟩ := hP ⟨g.1, hHP g.2⟩
  exact ⟨n, Subtype.ext (by simpa using congrArg Subtype.val hn)⟩

omit [Finite G] in
theorem isPGroup_two_bot : IsPGroup 2 (⊥ : Subgroup G) :=
  IsPGroup.of_card (n := 0) (by simp)

theorem mem_of_mem_sup_of_odd {N O : Subgroup G}
    (hO : O ≤ Subgroup.normalizer (N : Set G)) (hO2 : IsPGroup 2 O) {x : G} (hx : x ∈ N ⊔ O)
    (hodd : Odd (orderOf x)) : x ∈ N := by
  have hx' : x ∈ ((N ⊔ O : Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left N O hO] at hx'
  obtain ⟨n, hn, o, ho, rfl⟩ := Set.mem_mul.mp hx'
  have key : ∀ k : ℕ, ∃ n' ∈ N, (n * o) ^ k = n' * o ^ k := by
    intro k
    induction k with
    | zero => exact ⟨1, N.one_mem, by simp⟩
    | succ k ih =>
      obtain ⟨n', hn', e⟩ := ih
      have hc : o ^ k * n * (o ^ k)⁻¹ ∈ N :=
        (Subgroup.mem_normalizer_iff.mp (hO (O.pow_mem ho k)) n).mp hn
      refine ⟨n' * (o ^ k * n * (o ^ k)⁻¹), N.mul_mem hn' hc, ?_⟩
      rw [pow_succ, e, pow_succ]
      group
  obtain ⟨m, hm⟩ := hO2 ⟨o, ho⟩
  have hom : o ^ 2 ^ m = 1 := by simpa using congrArg Subtype.val hm
  obtain ⟨n', hn', e⟩ := key (2 ^ m)
  rw [hom, mul_one] at e
  have hxN : (n * o) ^ 2 ^ m ∈ N := e ▸ hn'
  rcases Nat.lt_or_ge 1 (orderOf (n * o)) with h1 | h1
  · have hcop : Nat.Coprime (2 ^ m) (orderOf (n * o)) :=
      Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hodd)
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    have e2 : n * o = ((n * o) ^ 2 ^ m) ^ u := by
      rw [← pow_mul, ← pow_mod_orderOf, hu, pow_one]
    rw [e2]
    exact N.pow_mem hxN u
  · have h1' : orderOf (n * o) = 1 := by
      have := orderOf_pos (n * o)
      omega
    rw [orderOf_eq_one_iff.mp h1']
    exact N.one_mem

omit [Finite G] in
theorem odd_mem_of_sup {A Q : Subgroup G} (hQ : IsPGroup 2 Q)
    (hQA : Q ≤ Subgroup.normalizer (A : Set G)) {x : G} (hx : x ∈ A ⊔ Q)
    (hodd : Odd (orderOf x)) : x ∈ A := by
  have hAn : (A.subgroupOf (A ⊔ Q)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
      (sup_le Subgroup.le_normalizer hQA)
  have hx' : x ∈ (↑(A ⊔ Q) : Set G) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left A Q hQA] at hx'
  obtain ⟨a, ha, q, hq, rfl⟩ := hx'
  obtain ⟨k, hk⟩ := hQ ⟨q, hq⟩
  set π := QuotientGroup.mk' (A.subgroupOf (A ⊔ Q))
  set y : ↥(A ⊔ Q) := ⟨a * q, hx⟩
  have hqa : q⁻¹ * a⁻¹ * q ∈ A := by
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ (hQA hq)) a⁻¹).mp (A.inv_mem ha)
    simpa using this
  have hπ : π y = π ⟨q, Subgroup.mem_sup_right hq⟩ := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa [y, mul_assoc] using hqa
  have h1 : π y ^ orderOf (a * q) = 1 := by
    rw [← map_pow]
    have : y ^ orderOf (a * q) = 1 := Subtype.ext (by simp [y, pow_orderOf_eq_one])
    rw [this, map_one]
  have h2 : π y ^ (2 ^ k) = 1 := by
    rw [hπ, ← map_pow]
    have : (⟨q, Subgroup.mem_sup_right hq⟩ : ↥(A ⊔ Q)) ^ (2 ^ k) = 1 :=
      Subtype.ext (by simpa using congrArg Subtype.val hk)
    rw [this, map_one]
  have hcop : Nat.Coprime (orderOf (a * q)) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)
  have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rw [hcop.gcd_eq_one, pow_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf] at h3
  exact h3

theorem perfect_le_of_le_sup_two {L N P : Subgroup G} (hLp : ⁅L, L⁆ = L) (hNL : N ≤ L)
    (hNn : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) (hP : IsPGroup 2 P) (hPL : P ≤ L)
    (hle : L ≤ N ⊔ P) : L ≤ N := by
  classical
  have hNnormal : (N.subgroupOf L).Normal := ⟨fun n hn l => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hNn l l.2 n hn⟩
  have : Group.IsPerfect ↥L := Subgroup.isPerfect_iff.mpr hLp
  have hQ2 : IsPGroup 2 (↥L ⧸ N.subgroupOf L) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hxN : x ∈ N.subgroupOf L ⊔ P.subgroupOf L := by
      rw [← Subgroup.subgroupOf_sup hNL hPL]
      exact hle x.2
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_left.mp hxN
    have hPpL : IsPGroup 2 (P.subgroupOf L) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPL).symm
    obtain ⟨k, hk⟩ := hPpL ⟨z, hz⟩
    refine ⟨k, ?_⟩
    have e : (QuotientGroup.mk x : ↥L ⧸ N.subgroupOf L) = QuotientGroup.mk z := by
      rw [← hyz, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).mpr hy, one_mul]
    rw [e, ← QuotientGroup.mk_pow]
    have : z ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
    rw [this, QuotientGroup.mk_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent (↥L ⧸ N.subgroupOf L) := hQ2.isNilpotent
  have hsub : Subsingleton (↥L ⧸ N.subgroupOf L) := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact Group.IsPerfect.not_isNilpotent (↥L ⧸ N.subgroupOf L) ‹_›
  intro x hx
  have h1 : (QuotientGroup.mk (⟨x, hx⟩ : ↥L) : ↥L ⧸ N.subgroupOf L) = 1 := Subsingleton.elim _ _
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1)

theorem three_mul_card_le_of_lt {A B : Subgroup G} (hB : IsPGroup 3 B) (hAB : A ≤ B)
    (hne : A ≠ B) : 3 * Nat.card A ≤ Nat.card B := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨b, hb⟩ := hB.exists_card_eq
  have hdvd : Nat.card A ∣ 3 ^ b := hb ▸ Subgroup.card_dvd_of_le hAB
  obtain ⟨a, ha, hacard⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  have hab : a < b := by
    rcases lt_or_eq_of_le ha with h | h
    · exact h
    · exfalso
      apply hne
      exact Subgroup.eq_of_le_of_card_ge hAB (by rw [hb, hacard, h])
  rw [hacard, hb]
  calc 3 * 3 ^ a = 3 ^ (a + 1) := by ring
    _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hab

end

section

variable {X : Type*} [Group X]

theorem exists_involution_normal_center [Finite X] {T Y : Subgroup X}
    (hT : IsPGroup 2 T) (hYT : Y ≤ T) (hYn : ∀ t ∈ T, ∀ y ∈ Y, t * y * t⁻¹ ∈ Y) (hY : Y ≠ ⊥) :
    ∃ z ∈ Y, orderOf z = 2 ∧ ∀ t ∈ T, t * z = z * t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent ↥T := hT.isNilpotent
  let Y' : Subgroup ↥T := Y.subgroupOf T
  have hY'n : Y'.Normal := ⟨fun y hy t => by
    show ((t * y * t⁻¹ : ↥T) : X) ∈ Y
    have : ((t * y * t⁻¹ : ↥T) : X) = (t : X) * (y : X) * (t : X)⁻¹ := rfl
    rw [this]
    exact hYn t t.2 y hy⟩
  have hY'ne : Y' ≠ ⊥ := by
    intro h
    apply hY
    rw [eq_bot_iff]
    intro y hy
    have : (⟨y, hYT hy⟩ : ↥T) ∈ Y' := hy
    rw [h, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.2 (congrArg Subtype.val this)
  have hne := Group.IsNilpotent.inf_center_ne_bot_of_normal hY'ne
  obtain ⟨c, hc1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hne
  have hcY : ((c : ↥T) : X) ∈ Y := (Subgroup.mem_inf.1 c.2).1
  have hcc := Subgroup.mem_center_iff.1 (Subgroup.mem_inf.1 c.2).2
  set g : X := ((c : ↥T) : X) with hg
  have hg1 : g ≠ 1 := fun h => hc1 (Subtype.ext (Subtype.ext h))
  have hgc : ∀ t ∈ T, t * g = g * t := fun t ht => congrArg Subtype.val (hcc ⟨t, ht⟩)
  obtain ⟨k, hk⟩ := hT (c : ↥T)
  have hgk : g ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have hord : orderOf g ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hgk
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hg1 (orderOf_eq_one_iff.1 (by simpa using hi))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  refine ⟨g ^ 2 ^ j, Y.pow_mem hcY _, ?_, fun t ht => ?_⟩
  · rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero) (by rw [hi]; exact pow_dvd_pow 2 (by omega)),
      hi, pow_succ, Nat.mul_div_cancel_left _ (pow_pos two_pos _)]
  · have hc : Commute t g := hgc t ht
    exact (hc.pow_right _).eq

theorem exists_mem_normalizer_of_lt_pGroup' {p : ℕ} [Fact p.Prime] [Finite X] {H P : Subgroup X}
    (hP : IsPGroup p P) (hHP : H < P) :
    ∃ x ∈ P, x ∉ H ∧ x ∈ Subgroup.normalizer (H : Set X) := by
  set IP : Subgroup P := H.subgroupOf P with hIP
  have hIPlt : IP < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hHP.ne (le_antisymm hHP.le fun x hx => ?_)
    have : (⟨x, hx⟩ : P) ∈ IP := by rw [htop]; trivial
    exact Subgroup.mem_subgroupOf.mp this
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt : IP < Subgroup.normalizer (IP : Set P) :=
    Group.normalizerCondition_of_isNilpotent IP hIPlt
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt hlt
  refine ⟨x, x.2, fun hx => hxnot (Subgroup.mem_subgroupOf.mpr hx), ?_⟩
  have hxsub : x ∈ (Subgroup.normalizer (H : Set X)).subgroupOf P := by
    rw [Subgroup.subgroupOf_normalizer_eq hHP.le]
    exact hxN
  exact Subgroup.mem_subgroupOf.mp hxsub

end

section

variable {X : Type} [Group X]

theorem isPGroup_sup_of_commutes [Finite X] {P P' : Subgroup X} (hP : IsPGroup 2 P)
    (hP' : IsPGroup 2 P')
    (hcomm : ∀ x ∈ P, ∀ y ∈ P', x * y = y * x) : IsPGroup 2 (P ⊔ P' : Subgroup X) := by
  have hN : P' ≤ Subgroup.normalizer (P : Set X) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    exact hcomm x hx y hy
  exact IsPGroup.to_sup_of_normal_left' hP hP' hN

end

section

variable {X : Type} [Group X] [Finite X]

theorem exists_a_of_lt {T P : Subgroup X} (hP2 : IsPGroup 2 P) (hTP : T < P) :
    ∃ y ∈ P, y ∈ Subgroup.normalizer (T : Set X) ∧ y ∉ T ∧ y * y ∈ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set I : Subgroup P := T.subgroupOf P with hIdef
  have hIlt : I < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => ?_
    obtain ⟨x, hxP, hxT⟩ := exists_mem_notMem_of_lt hTP
    have hx : (⟨x, hxP⟩ : P) ∈ I := by
      rw [htop]
      trivial
    exact hxT (Subgroup.mem_subgroupOf.mp hx)
  have : Group.IsNilpotent P := hP2.isNilpotent
  have hlt : I < Subgroup.normalizer (I : Set P) :=
    Group.normalizerCondition_of_isNilpotent (G := P) I hIlt
  obtain ⟨x, hxN, hxI⟩ := exists_mem_notMem_of_lt hlt
  have hxNorm : (x : X) ∈ Subgroup.normalizer (T : Set X) := by
    have hxsub : x ∈ (Subgroup.normalizer (T : Set X)).subgroupOf P := by
      rw [Subgroup.subgroupOf_normalizer_eq (le_of_lt hTP)]
      exact hxN
    exact Subgroup.mem_subgroupOf.mp hxsub
  have hxT : (x : X) ∉ T := fun h => hxI (Subgroup.mem_subgroupOf.mpr h)
  obtain ⟨e, he⟩ := hP2 x
  have hex : ∃ k : ℕ, (x : X) ^ (2 ^ k) ∈ T :=
    ⟨e, by rw [show (x : X) ^ 2 ^ e = ((x ^ 2 ^ e : P) : X) by simp, he]; exact T.one_mem⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, (x : X) ^ (2 ^ k) ∈ T ∧ ∀ m < k, (x : X) ^ (2 ^ m) ∉ T :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, pow_zero, pow_one] at hk
    exact hxT hk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hk' : (x : X) ^ (2 ^ k') ∉ T := hmin k' (Nat.lt_succ_self k')
  refine ⟨(x : X) ^ (2 ^ k'), P.pow_mem x.2 _, Subgroup.pow_mem _ hxNorm _, hk', ?_⟩
  rw [← pow_two, ← pow_mul, ← pow_succ]
  exact hk

end

section

variable {Y : Type} [Group Y] [Finite Y]

end

section

variable {Y : Type} {Q : Type} [Group Y] [Group Q] (φ : Y →* Q)

theorem exists_odd_preimage (hφs : Function.Surjective φ) (hker2 : IsPGroup 2 φ.ker) {x : Q}
    (hodd : Odd (orderOf x)) : ∃ g : Y, φ g = x ∧ Odd (orderOf g) := by
  obtain ⟨g₀, rfl⟩ := hφs x
  have hm : g₀ ^ orderOf (φ g₀) ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ := hker2 ⟨_, hm⟩
  have hk' : (g₀ ^ orderOf (φ g₀)) ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  set g₁ := g₀ ^ 2 ^ k with hg₁
  have hg₁o : orderOf g₁ ∣ orderOf (φ g₀) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [hg₁, ← pow_mul, mul_comm, pow_mul, hk']
  have hcop : Nat.Coprime (2 ^ k) (orderOf (φ g₀)) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨g₁ ^ b, by rw [map_pow, hg₁, map_pow, hb], ?_⟩
  exact (hodd.of_dvd_nat hg₁o).of_dvd_nat (orderOf_pow_dvd b)

end

section

variable {Ω : Type*} [Group Ω] [Finite Ω] {p : ℕ} [Fact p.Prime]

end

section

universe groupUniverse

theorem card_eq_one_of_isPGroup_of_coprime {A : Type*} [Group A] [Finite A]
    {p : ℕ} [Fact p.Prime] (hA : IsPGroup p A) (hcop : Nat.Coprime p (Nat.card A)) :
    Nat.card A = 1 := by
  rcases hA.exists_card_eq with ⟨n, hn⟩
  cases n with
  | zero => simpa [Nat.card_eq_fintype_card] using hn
  | succ n =>
      have hpdvd : p ∣ Nat.card A := by
        rw [hn]
        exact ⟨p ^ n, by rw [pow_succ, mul_comm]⟩
      exact absurd hpdvd ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp hcop)

theorem card_eq_one_of_isPGroup_two_of_odd {H : Type} [Group H] [Finite H]
    (hH : IsPGroup 2 H) (hodd : Odd (Nat.card H)) : Nat.card H = 1 := by
  obtain ⟨k, hk⟩ := hH.exists_card_eq
  have hk0 : k = 0 := by
    rcases k with _ | m
    · rfl
    · exfalso
      have heven : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ]; omega⟩
      exact (Nat.not_even_iff_odd.mpr (hk ▸ hodd)) heven
  rw [hk, hk0]
  simp

lemma card_le_two_of_isPGroup_perm_three {H : Subgroup (Equiv.Perm (Fin 3))}
    (hH : IsPGroup 2 H) : Nat.card H ≤ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp hH
  have hdvd : 2 ^ k ∣ 6 := by
    have h1 := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)), Fintype.card_perm,
      Fintype.card_fin, hk] at h1
    simpa [Nat.factorial] using h1
  have hk1 : k ≤ 1 := by
    by_contra h
    have h2 : 2 ^ 2 ∣ 6 := (pow_dvd_pow 2 (by omega)).trans hdvd
    omega
  rw [hk]
  calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
    _ = 2 := pow_one 2

theorem cfg_inf_eq_bot {Γ : Type*} [Group Γ] [Finite Γ] {S N : Subgroup Γ} (hS : IsPGroup 3 S)
    (hcop : Nat.Coprime 3 (Nat.card N)) : S ⊓ N = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨k, hk⟩ := hS ⟨x, hx.1⟩
  have hk' : x ^ (3 ^ k) = 1 := by simpa using congrArg Subtype.val hk
  have h1 : orderOf (⟨x, hx.2⟩ : ↥N) ∣ 3 ^ k :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hk'))
  have h2 : orderOf (⟨x, hx.2⟩ : ↥N) ∣ Nat.card N := orderOf_dvd_natCard _
  have h3 := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left k hcop) h1 h2
  have := orderOf_eq_one_iff.1 h3
  simpa using congrArg Subtype.val this

theorem chapter2_claim12_normal_of_index_eq_prime_of_isPGroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hGp : IsPGroup p G) (A : Subgroup G) (hindex : A.index = p) :
    A.Normal := by
  rcases hGp.exists_card_eq with ⟨n, hGcard⟩
  have hn_ne : n ≠ 0 := by
    intro hn
    have hcard_one : Nat.card G = 1 := by simpa [hn] using hGcard
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard_one).1
    have hAtop : A = ⊤ := by
      apply le_antisymm le_top
      intro x hx
      have hxone : x = 1 := Subsingleton.elim x 1
      simp [hxone]
    have hp_one : p = 1 := by simpa [hAtop] using hindex.symm
    exact (Fact.out : Nat.Prime p).ne_one hp_one
  apply Subgroup.normal_of_index_eq_minFac_card
  rw [hindex, hGcard]
  exact ((Fact.out : Nat.Prime p).pow_minFac hn_ne).symm

/-- Maximal subgroups of finite p-groups are normal. -/
lemma coatom_normal_of_isPGroup {R : Type*} [Group R] [Finite R] {p : ℕ} [Fact p.Prime]
    [Fact (IsPGroup p R)] {K : Subgroup R} (hK : IsCoatom K) : K.Normal := by
  let : Group.IsNilpotent R := IsPGroup.isNilpotent (p := p) (G := R) (h := Fact.out)
  exact Subgroup.NormalizerCondition.normal_of_coatom K
    (Group.normalizerCondition_of_isNilpotent (G := R)) hK

open scoped Pointwise in
/-- In a finite `p`-group, a subgroup of prime index is maximal and normal. -/
theorem covby_top_of_index_eq_prime
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (h : IsPGroup p G) {H : Subgroup G} (h_idx : H.index = p) :
    CovBy H ⊤ ∧ H.Normal := by
  have hp : p.Prime := Fact.out
  have (a b : Prop) : a ∧ b ↔ a ∧ (a → b) := by tauto
  rw [this]
  constructor
  · refine ⟨Ne.lt_top (fun htop => ?_), fun K hHK hKtop => ?_⟩
    · have hp_one : p = 1 := by
        simpa [htop] using h_idx.symm
      exact hp.ne_one hp_one
    · have hrel := Subgroup.relIndex_mul_index hHK.le
      have hprime : (H.relIndex K * K.index).Prime := by rwa [hrel, h_idx]
      rcases Nat.prime_mul_iff.mp hprime with ⟨_, hindex_one⟩ | ⟨_, hrel_one⟩
      · rw [Subgroup.index_eq_one] at hindex_one
        simp [hindex_one] at hKtop
      · rw [Subgroup.relIndex_eq_one] at hrel_one
        exact hHK.not_ge hrel_one
  · intro hmax
    simp only [covBy_top_iff] at hmax
    have hnil : Group.IsNilpotent G := IsPGroup.isNilpotent (p := p) h
    exact Subgroup.NormalizerCondition.normal_of_coatom H
      (Group.normalizerCondition_of_isNilpotent (G := G)) hmax

theorem duad_not_isPGroup_two_of_three_dvd {Γ : Type*} [Group Γ] [Finite Γ]
    {H : Subgroup Γ} (h3 : 3 ∣ Nat.card ↥H) : ¬ IsPGroup 2 ↥H := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hk ▸ h3)) (by norm_num)

open scoped Pointwise in
theorem e6QTwoN_sylow_conj_of_card_eq
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {X P₁ P₂ : Subgroup G} (hP₁ : P₁ ≤ X) (hP₂ : P₂ ≤ X)
    (hP₁g : IsPGroup p P₁) (hP₂g : IsPGroup p P₂) (hcard : Nat.card P₁ = Nat.card P₂)
    (hindex : ¬ p ∣ (P₁.subgroupOf X).index) :
    ∃ z ∈ X, P₂.map (MulAut.conj z).toMonoidHom = P₁ := by
  have h₁ : IsPGroup p (P₁.subgroupOf X) := hP₁g.comap_subtype
  have h₂ : IsPGroup p (P₂.subgroupOf X) := hP₂g.comap_subtype
  have hc₁ : Nat.card (P₁.subgroupOf X) = Nat.card P₁ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₁).toEquiv
  have hc₂ : Nat.card (P₂.subgroupOf X) = Nat.card P₂ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₂).toEquiv
  have hindex₂ : ¬ p ∣ (P₂.subgroupOf X).index := by
    have e₁ := (P₁.subgroupOf X).card_mul_index
    have e₂ := (P₂.subgroupOf X).card_mul_index
    rw [hc₁, hcard] at e₁
    rw [hc₂] at e₂
    have hpos : 0 < Nat.card P₂ := Nat.card_pos
    have : (P₂.subgroupOf X).index = (P₁.subgroupOf X).index :=
      Nat.eq_of_mul_eq_mul_left hpos (e₂.trans e₁.symm)
    rwa [this]
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq X (h₂.toSylow hindex₂) (h₁.toSylow hindex)
  refine ⟨z, z.2, ?_⟩
  have hz' : MulAut.conj z • P₂.subgroupOf X = P₁.subgroupOf X := by
    have := congrArg (fun S : Sylow p X => (S : Subgroup X)) hz
    simpa [Sylow.coe_subgroup_smul] using this
  have hle : P₂.map (MulAut.conj (z : G)).toMonoidHom ≤ P₁ := by
    rintro _ ⟨g, hg, rfl⟩
    have hmem : MulAut.conj z • (⟨g, hP₂ hg⟩ : X) ∈ MulAut.conj z • P₂.subgroupOf X :=
      Subgroup.smul_mem_pointwise_smul _ _ _ (by simpa [Subgroup.mem_subgroupOf] using hg)
    rw [hz', Subgroup.mem_subgroupOf] at hmem
    simpa [MulAut.conj_apply] using hmem
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [hcard]
  exact (Nat.card_congr
    (Subgroup.equivMapOfInjective P₂ _ (MulAut.conj (z : G)).injective).toEquiv).le

theorem eq_bot_of_isPGroup_two_of_odd_card
    {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    (hA_two : IsPGroup 2 A) (hA_odd : Odd (Nat.card A)) :
    A = ⊥ := by
  obtain ⟨n, hn⟩ := hA_two.exists_card_eq
  have hn_zero : n = 0 := by
    by_contra hn_ne
    have hEven : Even (Nat.card A) := by
      rw [hn]
      exact even_two.pow_of_ne_zero hn_ne
    exact (Nat.not_even_iff_odd.mpr hA_odd) hEven
  apply Subgroup.card_eq_one.mp
  simpa [hn_zero] using hn

theorem eq_bot_of_isPGroup_two_of_odd_card_le {G : Type*} [Group G] [Finite G]
    {A Z : Subgroup G} (hA : IsPGroup 2 A) (hZ : Odd (Nat.card Z)) (hAZ : A ≤ Z) :
    A = ⊥ := by
  obtain ⟨k, hk⟩ := hA.exists_card_eq
  have hAodd : Odd (Nat.card A) :=
    Odd.of_dvd_nat hZ (Subgroup.card_dvd_of_le hAZ)
  have hk0 : k = 0 := by
    by_contra hk0
    have heven : Even (2 ^ k) := Nat.even_pow.mpr ⟨even_two, hk0⟩
    exact (Nat.not_even_iff_odd.mpr hAodd) (hk ▸ heven)
  rw [Subgroup.eq_bot_iff_card, hk, hk0, pow_zero]

theorem eq_bot_of_normal_isPGroup_of_mulEquiv' {G Y : Type*} [Group G] [Group Y] (e : G ≃* Y)
    (hY : ∀ P : Subgroup Y, P.Normal → IsPGroup 2 P → P = ⊥) {P : Subgroup G} (hP : P.Normal)
    (h2 : IsPGroup 2 P) : P = ⊥ :=
  (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp
    (hY (P.map e.toMonoidHom) (hP.map e.toMonoidHom e.surjective) (h2.map e.toMonoidHom))

theorem eq_bot_of_pGroup_coprime {G : Type} [Group G] [Finite G]
    {X : Subgroup G} {r : ℕ} (hr : r.Prime) (h1 : IsPGroup r X)
    (h2 : Nat.Coprime r (Nat.card X)) : X = ⊥ := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp h1
  rw [hn] at h2
  have hn0 : n = 0 := by
    by_contra hn0
    have : r ∣ r ^ n := dvd_pow_self r hn0
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_one (h2 ▸ Nat.dvd_gcd (dvd_refl r) this))
  rw [hn0, pow_zero] at hn
  exact Subgroup.eq_bot_of_card_eq _ hn

theorem eq_of_isPGroup_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {K T W : Subgroup G}
    (hT : Nat.card ↥T = p ^ (Nat.card ↥K).factorization p)
    (hTW : T ≤ W) (hWK : W ≤ K) (hWp : IsPGroup p ↥W) : W = T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hWp
  have hdvd : p ^ k ∣ Nat.card ↥K := hk ▸ Subgroup.card_dvd_of_le hWK
  have hKne : Nat.card ↥K ≠ 0 := Nat.card_pos.ne'
  have hle : k ≤ (Nat.card ↥K).factorization p := (hp.pow_dvd_iff_le_factorization hKne).1 hdvd
  refine (Subgroup.eq_of_le_of_card_ge hTW ?_).symm
  rw [hk, hT]
  exact Nat.pow_le_pow_right hp.pos hle

theorem eq_one_of_isPGroup_of_not_dvd {X : Type*} [Group X] [Finite X]
    {q : ℕ} (hq : q.Prime) {S D : Subgroup X} (hS : IsPGroup q S)
    (hD : ¬ q ∣ Nat.card D) {z : X} (hzS : z ∈ S) (hzD : z ∈ D) : z = 1 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hordS : orderOf z ∣ Nat.card S := Subgroup.orderOf_dvd_natCard S hzS
  obtain ⟨n, hn⟩ := hS.exists_card_eq
  have hqpow : orderOf z ∣ q ^ n := hn ▸ hordS
  have hznotq : ¬ q ∣ orderOf z := fun hd =>
    hD (hd.trans (Subgroup.orderOf_dvd_natCard D hzD))
  have hcop : Nat.Coprime (orderOf z) (q ^ n) :=
    Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hq).mpr hznotq).symm
  exact orderOf_eq_one_iff.mp (hcop.eq_one_of_dvd hqpow)

theorem eq_one_of_isPGroup_three {H : Type*} [Group H] {Q : Subgroup H} (hQ : IsPGroup 3 Q)
    {q : H} (hq : q ∈ Q) (h2 : q * q = 1) : q = 1 := by
  obtain ⟨k, hk⟩ := hQ ⟨q, hq⟩
  have h1 : orderOf (⟨q, hq⟩ : Q) ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2' : orderOf (⟨q, hq⟩ : Q) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa [sq] using h2))
  have hcop : Nat.Coprime (3 ^ k) 2 := Nat.Coprime.pow_left k (by norm_num)
  have h1' : orderOf (⟨q, hq⟩ : Q) = 1 :=
    Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2')
  exact congrArg Subtype.val (orderOf_eq_one_iff.1 h1')

theorem eq_one_of_mem_of_pow_prime_eq_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {R : Subgroup G} (hR : IsPGroup 2 R) {w : G} (hw : w ∈ R) (hwp : w ^ p = 1) : w = 1 := by
  obtain ⟨k, hk⟩ := hR ⟨w, hw⟩
  have hk' : w ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hcop : Nat.Coprime p (2 ^ k) := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right k
  have h := pow_gcd_eq_one.mpr ⟨hwp, hk'⟩
  rwa [hcop.gcd_eq_one, pow_one] at h

theorem even_card_of_isPGroup_le {G : Type} [Group G] [Finite G] {Q X : Subgroup G}
    (hQ : IsPGroup 2 Q) (hne : Q ≠ ⊥) (hle : Q ≤ X) : Even (Nat.card X) := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hQ
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hne
    rw [pow_zero] at hn
    exact Subgroup.eq_bot_of_card_eq Q hn
  have h2 : 2 ∣ Nat.card X := by
    have := Subgroup.card_dvd_of_le hle
    rw [hn] at this
    exact (dvd_pow_self 2 hn0).trans this
  exact even_iff_two_dvd.2 h2

theorem exists_involution_of_nontrivial_two_group {Γ : Type*} [Group Γ] [Finite Γ]
    {P : Subgroup Γ} (hP2 : IsPGroup 2 P) (hPne : P ≠ ⊥) :
    ∃ z ∈ P, z ^ 2 = 1 ∧ z ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_ne_one : Nat.card ↥P ≠ 1 := by
    intro h1
    exact hPne (Subgroup.card_eq_one.mp h1)
  obtain ⟨n, hn⟩ := hP2.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hcard_ne_one (by simpa using hn)
  have h2dvd : 2 ∣ Nat.card ↥P := by
    rw [hn]
    exact dvd_pow_self 2 hn0
  obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card' (G := ↥P) 2 h2dvd
  refine ⟨x, x.2, ?_, ?_⟩
  · have := pow_orderOf_eq_one x
    rw [hxord] at this
    simpa using congrArg (fun y : ↥P => (y : Γ)) this
  · intro h
    have hord : orderOf x = 1 := orderOf_eq_one_iff.mpr (Subtype.ext h)
    rw [hord] at hxord
    omega

theorem exists_isPGroup_map_eq_and_lift {H L : Type*} [Group H] [Group L] [Finite H] {p : ℕ}
    [Fact p.Prime] (f : H →* L) (hf : Function.Surjective f) {E : Subgroup L}
    (hE : IsPGroup p E) :
    ∃ S : Subgroup H, IsPGroup p S ∧ S.map f = E ∧
      ∀ t ∈ Subgroup.normalizer (E : Set L), ∃ n ∈ Subgroup.normalizer (S : Set H), f n = t := by
  set M : Subgroup H := E.comap f with hM
  obtain ⟨Q⟩ : Nonempty (Sylow p M) := inferInstance
  set S : Subgroup H := (Q : Subgroup M).map M.subtype with hS
  have hSM : S ≤ M := Subgroup.map_subtype_le _
  have hSE : S.map f = E := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr hSM) fun e he => ?_
    let P : Sylow p E := Q.mapSurjective (f.subgroupComap_surjective E hf)
    have htop : (⊤ : Subgroup E) ≤ (P : Subgroup E) :=
      P.maximal_isPGroup.2 (hE.to_subgroup ⊤) le_top
    have hmem : (⟨e, he⟩ : E) ∈ (P : Subgroup E) := htop (Subgroup.mem_top _)
    rw [Sylow.coe_mapSurjective] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    exact ⟨x, ⟨x, hx, rfl⟩, congrArg Subtype.val hxe⟩
  refine ⟨S, Q.isPGroup.map M.subtype, hSE, fun t ht => ?_⟩
  obtain ⟨h, rfl⟩ := hf t
  set S' : Subgroup H := S.map (MulAut.conj h⁻¹).toMonoidHom with hS'
  have hmemS' : ∀ x, x ∈ S' ↔ h * x * h⁻¹ ∈ S := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using hy
    · intro hx
      exact ⟨h * x * h⁻¹, hx, by simp [mul_assoc]⟩
  have hS'M : S' ≤ M := by
    intro x hx
    have h1 : f (h * x * h⁻¹) ∈ E := hSM ((hmemS' x).mp hx)
    rw [map_mul, map_mul, map_inv] at h1
    exact (Subgroup.mem_normalizer_iff.mp ht (f x)).mpr h1
  have hcard : Nat.card (S'.subgroupOf M) = p ^ (Nat.card M).factorization p := by
    calc Nat.card (S'.subgroupOf M) = Nat.card S' :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS'M).toEquiv
      _ = Nat.card S := Subgroup.card_map_of_injective (MulAut.conj h⁻¹).injective
      _ = Nat.card (Q : Subgroup M) := Subgroup.card_map_of_injective M.subtype_injective
      _ = _ := Sylow.card_eq_multiplicity Q
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq M Q (Sylow.ofCard (S'.subgroupOf M) hcard)
  have hcN : h * (c : H) ∈ Subgroup.normalizer (S : Set H) := by
    refine Subgroup.mem_normalizer_fintype fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 : c * y * c⁻¹ ∈ ((c • Q : Sylow p M) : Subgroup M) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul y (MulAut.conj c) _ hy
    rw [hc, Sylow.coe_ofCard, Subgroup.mem_subgroupOf] at h1
    have h2 := (hmemS' _).mp h1
    have e : h * (c : H) * (y : H) * (h * (c : H))⁻¹ =
        h * ((c * y * c⁻¹ : M) : H) * h⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    change h * (c : H) * (y : H) * (h * (c : H))⁻¹ ∈ S
    rw [e]
    exact h2
  have hcE : f (c : H) ∈ S.map f := by
    rw [hSE]
    exact c.2
  obtain ⟨s, hs, hsc⟩ := hcE
  refine ⟨h * c * s⁻¹, Subgroup.mul_mem _ hcN (Subgroup.le_normalizer (S.inv_mem hs)), ?_⟩
  rw [map_mul, map_mul, map_inv, hsc, mul_inv_cancel_right]

open scoped IsMulCommutative in
/-- Schur-Zassenhaus gives a group-theoretic section of a surjective map whose
kernel has order a power of `p` and whose quotient has order coprime to `p`. -/
theorem exists_monoidHom_rightInverse_of_surjective_isPGroup_ker
    {E Q : Type u} [Group E] [Group Q] [Finite E] [Finite Q]
    {p : ℕ} [Fact p.Prime]
    (φ : E →* Q) (hφ : Function.Surjective φ)
    (hker : IsPGroup p φ.ker) (hcop : Nat.Coprime p (Nat.card Q)) :
    ∃ σ : Q →* E, Function.RightInverse σ φ := by
  classical
  have : φ.ker.Normal := inferInstance
  have hkerCard : Nat.Coprime (Nat.card φ.ker) φ.ker.index := by
    rcases (IsPGroup.iff_card (p := p) (G := φ.ker)).1 hker with ⟨n, hcard⟩
    have hindex : φ.ker.index = Nat.card Q := by
      rw [Subgroup.index_ker]
      calc
        Nat.card φ.range = Nat.card (⊤ : Subgroup Q) := by
          rw [φ.range_eq_top_of_surjective hφ]
        _ = Nat.card Q := Subgroup.card_top
    rw [hcard, hindex]
    exact hcop.pow_left n
  rcases Subgroup.exists_right_complement'_of_coprime
      (N := φ.ker) hkerCard with
    ⟨K, hcomp⟩
  have hcomp' : K.IsComplement' φ.ker := hcomp.symm
  let e : E ⧸ φ.ker ≃* K := hcomp'.QuotientMulEquiv
  let qIso : E ⧸ φ.ker ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ
  let σ : Q →* E := K.subtype.comp (e.toMonoidHom.comp qIso.symm.toMonoidHom)
  refine ⟨σ, ?_⟩
  intro q
  rcases hφ q with ⟨x, rfl⟩
  dsimp [σ, qIso, e]
  have hq :
      (QuotientGroup.mk' φ.ker
          (hcomp'.QuotientMulEquiv
            ((QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ x)) : E)) =
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ x) := by
    exact Subgroup.IsComplement.quotientGroupMk_leftQuotientEquiv hcomp' _
  have hq' :
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)
        (QuotientGroup.mk' φ.ker
          (hcomp'.QuotientMulEquiv
            ((QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ x)) : E)) =
        φ x := by
    rw [hq, MulEquiv.apply_symm_apply]
  simpa [QuotientGroup.quotientKerEquivOfSurjective] using hq'

theorem exists_ne_one_fixed_of_pgroup {A : Type*} [Group A] [Finite A] {p : ℕ}
    [hp : Fact p.Prime] (hA : IsPGroup p A) (hA1 : 1 < Nat.card A)
    {Y : Subgroup (MulAut A)} (hY : IsPGroup p Y) :
    ∃ a : A, a ≠ 1 ∧ ∀ y ∈ Y, (y : MulAut A) a = a := by
  classical
  have hmod := hY.card_modEq_card_fixedPoints A
  obtain ⟨n, hn⟩ := hA.exists_card_eq
  have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero] at hn; omega
  have hpA : Nat.card A ≡ 0 [MOD p] := by
    rw [hn, Nat.modEq_zero_iff_dvd]
    exact dvd_pow_self p hn0
  have hfix : Nat.card (MulAction.fixedPoints Y A) ≡ 0 [MOD p] := hmod.symm.trans hpA
  have h1 : (1 : A) ∈ MulAction.fixedPoints Y A := fun y => map_one (y : MulAut A)
  have hcard : 1 < Nat.card (MulAction.fixedPoints Y A) := by
    have hpos : 0 < Nat.card (MulAction.fixedPoints Y A) := Nat.card_pos_iff.mpr
      ⟨⟨⟨1, h1⟩⟩, inferInstance⟩
    have := Nat.modEq_zero_iff_dvd.mp hfix
    have := Nat.le_of_dvd hpos this
    have := hp.out.two_le
    omega
  have := Finite.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨⟨a, ha⟩, ha1⟩ := exists_ne (⟨1, h1⟩ : MulAction.fixedPoints Y A)
  exact ⟨a, fun h0 => ha1 (Subtype.ext h0), fun y hy => ha ⟨y, hy⟩⟩

open Subgroup in
theorem exists_ne_one_mem_centralizer_of_pGroup
    {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime] {T U : Subgroup H}
    (hT : IsPGroup p T) (hUT : U ≤ T) (hUn : T ≤ normalizer (U : Set H)) (hU : U ≠ ⊥) :
    ∃ u ∈ U, u ≠ 1 ∧ u ∈ centralizer (T : Set H) := by
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnormal : (U.subgroupOf T).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hUn
  have hne : U.subgroupOf T ≠ ⊥ := by
    intro h
    apply hU
    rw [← Subgroup.map_subgroupOf_eq_of_le hUT, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  refine ⟨y, hy.1, fun h => hy1 (Subtype.ext (Subtype.ext h)), ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)

theorem exists_pow_three_mem_center_of_normal {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 3 P) {V : Subgroup P} [V.Normal] (hV : V ≠ ⊥) :
    ∃ w ∈ V, w ≠ 1 ∧ w ^ 3 = 1 ∧ w ∈ Subgroup.center P := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have h1 : V ⊓ Subgroup.center P ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hV
  have : Nontrivial ↥(V ⊓ Subgroup.center P) := (Subgroup.nontrivial_iff_ne_bot _).mpr h1
  obtain ⟨n, hn, hcard⟩ :=
    (hP.to_subgroup (V ⊓ Subgroup.center P)).nontrivial_iff_card.mp inferInstance
  have h3 : 3 ∣ Nat.card ↥(V ⊓ Subgroup.center P) := hcard ▸ dvd_pow_self 3 hn.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
  refine ⟨(x : P), x.2.1, ?_, ?_, x.2.2⟩
  · intro h
    have hx1 : x = 1 := Subtype.ext h
    rw [hx1, orderOf_one] at hx
    omega
  · have := pow_orderOf_eq_one x
    rw [hx] at this
    simpa using congrArg Subtype.val this

theorem exists_smul_eq_self_ne_zero {G V : Type*} [Group G] [MulAction G V]
    [AddCommGroup V] [Finite V] (hG : IsPGroup 2 G) (h2 : ∀ a : V, a + a = 0) (A : AddSubgroup V)
    (hA : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (h0 : ∀ g : G, g • (0 : V) = 0) {a₀ : V}
    (ha₀ : a₀ ∈ A) (ha₀' : a₀ ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ ∀ g : G, g • a = a := by
  let S : SubMulAction G V := ⟨(A : Set V), fun g a ha => hA g a ha⟩
  have hdvd : 2 ∣ Nat.card S := by
    have h1 : addOrderOf (⟨a₀, ha₀⟩ : A) = 2 := by
      rw [AddSubgroup.addOrderOf_mk]
      exact addOrderOf_eq_prime (by rw [two_nsmul]; exact h2 a₀) ha₀'
    have h3 : Nat.card S = Nat.card A := Nat.card_congr (Equiv.refl _)
    rw [h3, ← h1]
    exact addOrderOf_dvd_natCard _
  have hfix0 : (⟨0, A.zero_mem⟩ : S) ∈ MulAction.fixedPoints G S := fun g =>
    Subtype.ext (h0 g)
  obtain ⟨b, hb, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hdvd hfix0
  refine ⟨b.1, b.2, fun h => hne (Subtype.ext h.symm), fun g => ?_⟩
  exact congrArg Subtype.val (hb g)

theorem exists_subgroup_card_two_mul {K : Type*} [Group K] [Finite K] [Nontrivial K]
    (h2 : IsPGroup 2 K) : ∃ M : Subgroup K, Nat.card K = 2 * Nat.card M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := h2.exists_card_eq
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 : Nat.card K = 1 := by simpa using hm
    exact (Finite.one_lt_card (α := K)).ne' h1
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card (n := m - 1) Nat.prime_two
    h2 (by rw [hm]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1))
  refine ⟨M, ?_⟩
  rw [hm, hM, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]

theorem exists_sylow_normalized_of_not_dvd {G : Type*} [Group G] [Finite G] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (L B : Subgroup G) (hBp : IsPGroup p B) (hBL : B ≤ Subgroup.normalizer (L : Set G))
    (hcop : ¬ p ∣ Nat.card L) :
    ∃ Q : Subgroup G, Q ≤ L ∧ IsPGroup q Q ∧
      (∀ n : ℕ, q ^ n ∣ Nat.card L → q ^ n ∣ Nat.card Q) ∧
        B ≤ Subgroup.normalizer (Q : Set G) := by
  classical
  let φ : B →* MulAut L := L.normalizerMonoidHom.comp (Subgroup.inclusion hBL)
  let _ : MulDistribMulAction B L := MulDistribMulAction.compHom L φ
  let _ : MulAction B (Sylow q L) := Sylow.pointwiseMulAction
  have hcard : ¬ p ∣ Nat.card (Sylow q L) := by
    intro h
    obtain ⟨Q₁⟩ : Nonempty (Sylow q L) := inferInstance
    exact hcop (h.trans (Q₁.card_dvd_index.trans (Q₁ : Subgroup L).index_dvd_card))
  obtain ⟨Q₀, hQ₀⟩ := hBp.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q L) hcard
  refine ⟨(Q₀ : Subgroup L).map L.subtype, Subgroup.map_subtype_le _, Q₀.isPGroup.map _,
    fun n hn => ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective L)]
    exact Q₀.pow_dvd_card_of_pow_dvd_card hn
  · rw [Subgroup.le_normalizer_iff]
    rintro b hb _ ⟨y, hy, rfl⟩
    have hfix : (⟨b, hb⟩ : B) • Q₀ = Q₀ := (MulAction.mem_fixedPoints.mp hQ₀) ⟨b, hb⟩
    have hmem : (⟨b, hb⟩ : B) • y ∈ (Q₀ : Subgroup L) := by
      have h := Subgroup.smul_mem_pointwise_smul y (⟨b, hb⟩ : B) (Q₀ : Subgroup L) hy
      rwa [← Sylow.pointwise_smul_def, hfix] at h
    refine ⟨_, hmem, ?_⟩
    change (((L.normalizerMonoidHom) (Subgroup.inclusion hBL ⟨b, hb⟩)) y : G) = _
    rw [Subgroup.normalizerMonoidHom_apply_apply_coe]
    rfl

theorem false_of_orderOf_eq_three {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsPGroup 2 H) {y : G} (hy : y ∈ H) (h3 : orderOf y = 3) : False := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hH ⟨y, hy⟩
  rw [Subgroup.orderOf_mk, h3] at hk
  rcases k with _ | k
  · norm_num at hk
  · have h2 : 2 ∣ 3 := hk ▸ dvd_pow_self 2 (Nat.succ_ne_zero k)
    omega

theorem ggSporKRestFi22_le_of_not_dvd_index {M : Type*} [Group M] [Finite M] {p : ℕ}
    [Fact p.Prime] {D' P : Subgroup M} [D'.Normal] (hP : IsPGroup p P) (hcop : ¬ p ∣ D'.index) :
    P ≤ D' := by
  have h1 : IsPGroup p ↥(P.map (QuotientGroup.mk' D')) := hP.map _
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h1
  have h2 : Nat.card ↥(P.map (QuotientGroup.mk' D')) ∣ D'.index := by
    rw [Subgroup.index_eq_card]
    exact Subgroup.card_subgroup_dvd_card _
  have hn0 : n = 0 := by
    by_contra h
    exact hcop (dvd_trans (dvd_pow_self p h) (hn ▸ h2))
  rw [hn0, pow_zero] at hn
  have hbot : P.map (QuotientGroup.mk' D') = ⊥ := Subgroup.eq_bot_of_card_eq _ hn
  intro x hx
  have hmem : QuotientGroup.mk' D' x ∈ P.map (QuotientGroup.mk' D') := ⟨x, hx, rfl⟩
  rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  exact hmem

lemma he42s7_isPGroup_two {Γ : Type} [Group Γ] (P : Subgroup Γ)
    (h : ∀ x ∈ P, x * x = 1) : IsPGroup 2 P := by
  intro g
  refine ⟨1, Subtype.ext ?_⟩
  have h2 := h _ g.2
  simp [pow_two, h2]

open scoped Pointwise in
/-- The prime-power operator base case in the second induction of Huppert I.18.2. -/
theorem huppert_I_18_2_b_principal_cocycle_of_pgroup_operator
    {X : Type u} {A : Type v}
    [Group X] [Finite X] [Group A] [Finite A]
    [MulDistribMulAction A X] {r : ℕ} [Fact r.Prime] [Fact (IsPGroup r A)]
    (hcoprime : Nat.Coprime r (Nat.card X))
    (c : A → X) (hc : ∀ a b : A, c (a * b) = c a * (a • c b)) :
    ∃ x : X, ∀ a : A, c a = x * (a • x)⁻¹ := by
  classical
  let originalSmul : A → X → X := fun a x => a • x
  have hc_one : c 1 = 1 := by
    have h : c 1 = c 1 * c 1 := by simpa using hc 1 1
    calc
      c 1 = (c 1)⁻¹ * (c 1 * c 1) := by simp
      _ = (c 1)⁻¹ * c 1 := by rw [← h]
      _ = 1 := by simp
  let : MulAction A X :=
    { smul := fun a x => c a * originalSmul a x
      one_smul := by
        intro x
        change c 1 * originalSmul 1 x = x
        dsimp [originalSmul]
        simp [hc_one]
      mul_smul := by
        intro a b x
        change c (a * b) * originalSmul (a * b) x =
          c a * originalSmul a (c b * originalSmul b x)
        dsimp [originalSmul]
        rw [hc a b]
        simp [smul_mul', smul_smul, mul_assoc] }
  have hr_not_dvd : ¬ r ∣ Nat.card X :=
    ((Fact.out : Nat.Prime r).coprime_iff_not_dvd).1 hcoprime
  rcases (Fact.out : IsPGroup r A).nonempty_fixed_point_of_prime_not_dvd_card
      X hr_not_dvd with
    ⟨x, hxfix⟩
  refine ⟨x, ?_⟩
  intro a
  have hx : c a * originalSmul a x = x := by
    have hfix := (MulAction.mem_fixedPoints.mp hxfix) a
    change c a * originalSmul a x = x at hfix
    exact hfix
  show c a = x * (originalSmul a x)⁻¹
  calc
    c a = (c a * originalSmul a x) * (originalSmul a x)⁻¹ := by simp
    _ = x * (originalSmul a x)⁻¹ := by rw [hx]

theorem i1810_le_of_not_dvd_index {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P N : Subgroup G} [N.Normal] (hP : IsPGroup p P) (hN : ¬ p ∣ N.index) : P ≤ N := by
  have himage : IsPGroup p (P.map (QuotientGroup.mk' N)) := hP.map _
  obtain ⟨k, hk⟩ := himage.exists_card_eq
  have hdvd : Nat.card (P.map (QuotientGroup.mk' N)) ∣ N.index := by
    rw [Subgroup.index]
    exact Subgroup.card_subgroup_dvd_card _
  cases k with
  | zero =>
    rw [pow_zero] at hk
    have h1 := Subgroup.card_eq_one.1 hk
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
  | succ k => exact absurd ((dvd_pow_self p k.succ_ne_zero).trans (hk ▸ hdvd)) hN

theorem induced_isTwoPower {G : Type*} [Group G] {K Y : Subgroup G}
    (hYK : Y ≤ Subgroup.normalizer (K : Set G)) (hY2 : IsPGroup 2 Y) {y : G} (hy : y ∈ Y) :
    ∃ k : ℕ, K.normalizerMonoidHom ⟨y, hYK hy⟩ ^ 2 ^ k = 1 := by
  obtain ⟨k, hk⟩ := hY2 ⟨y, hy⟩
  refine ⟨k, ?_⟩
  have h1 : (⟨y, hYK hy⟩ : Subgroup.normalizer (K : Set G)) ^ 2 ^ k = 1 := by
    apply Subtype.ext
    have := congrArg Subtype.val hk
    simpa using this
  rw [← map_pow, h1, map_one]

theorem inf_center_eq_bot_of_isPGroup_two_of_oddCenter {X : Type} [Group X] [Finite X]
    {W : Subgroup X} (hW : IsPGroup 2 W) (hodd : Odd (Nat.card (Subgroup.center X))) :
    W ⊓ Subgroup.center X = ⊥ := by
  have h2 : IsPGroup 2 (W ⊓ Subgroup.center X : Subgroup X) := hW.to_le inf_le_left
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h2
  have hdvd : Nat.card ↥(W ⊓ Subgroup.center X) ∣ Nat.card (Subgroup.center X) :=
    Subgroup.card_dvd_of_le inf_le_right
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    by_contra hkne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    have h2dvd : 2 ∣ 2 ^ (j + 1) := ⟨2 ^ j, by rw [pow_succ]; ring⟩
    exact hodd.not_two_dvd_nat (dvd_trans h2dvd hdvd)
  rw [hk0, pow_zero] at hk
  exact Subgroup.eq_bot_of_card_eq (H := W ⊓ Subgroup.center X) hk

theorem inf_pgroups_trivial {A : Type*} [Group A] {X Y : Subgroup A} {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (hX : IsPGroup p X) (hY : IsPGroup q Y)
    {x : A} (hxX : x ∈ X) (hxY : x ∈ Y) : x = 1 := by
  obtain ⟨a, ha⟩ := hX ⟨x, hxX⟩
  obtain ⟨b, hb⟩ := hY ⟨x, hxY⟩
  have h1 : orderOf x ∣ p ^ a := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ha)
  have h2 : orderOf x ∣ q ^ b := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hb)
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem injective_of_isPGroup_ker_of_odd' {G Y : Type*} [Group G] [Group Y] [Finite G]
    (f : G →* Y) (hk : IsPGroup 2 f.ker) (hG : Odd (Nat.card G)) : Function.Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk'⟩ := hk.exists_card_eq
  have hdvd : Nat.card f.ker ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  rw [hk'] at hdvd
  have hk0 : k = 0 := by
    by_contra hk0
    exact (Nat.not_even_iff_odd.mpr hG) (even_iff_two_dvd.mpr ((dvd_pow_self 2 hk0).trans hdvd))
  rw [hk0, pow_zero] at hk'
  exact Subgroup.eq_bot_of_card_eq _ hk'

theorem isCyclic_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {p : ℕ}
    (h : ∀ P : Subgroup (MulAut X), IsPGroup p P → IsCyclic P) :
    ∀ P : Subgroup (MulAut Y), IsPGroup p P → IsCyclic P := by
  intro P hP
  let ι := (MulAut.congr e.symm).subgroupMap P
  exact ι.isCyclic.mpr (h _ (hP.of_surjective ι ι.surjective))

theorem isPGroup_map_L3B2b {G G' : Type*} [Group G] [Group G'] {p : ℕ} (f : G →* G')
    {H : Subgroup G} (hH : IsPGroup p ↥H) : IsPGroup p ↥(H.map f) := by
  intro d
  obtain ⟨x, hx, hxd⟩ := Subgroup.mem_map.mp d.2
  obtain ⟨n, hn⟩ := hH ⟨x, hx⟩
  refine ⟨n, Subtype.ext ?_⟩
  have hx1 : x ^ p ^ n = 1 := by
    have h := congrArg Subtype.val hn
    simpa using h
  simp only [Subgroup.coe_pow, Subgroup.coe_one]
  rw [← hxd, ← map_pow, hx1, map_one]

theorem isPGroup_of_forall_prime_eq {G : Type*} [Group G] [Finite G] {p : ℕ}
    (h : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r = p) : IsPGroup p G := by
  have hcard : Nat.card G = p ^ (Nat.card G).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun hr hd => h _ hr hd)
  exact IsPGroup.of_card hcard

open Subgroup in
theorem k891hgammao3_exists_normalizer_grows {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {P B : Subgroup G} (hP : IsPGroup p P) (hBP : B ≤ P)
    (hne : B ≠ P) : ∃ x ∈ P, x ∈ normalizer (B : Set G) ∧ x ∉ B := by
  have hnil : Group.IsNilpotent ↥P := hP.isNilpotent
  have hlt : B.subgroupOf P < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hne (le_antisymm hBP ?_)
    intro x hx
    have : (⟨x, hx⟩ : ↥P) ∈ B.subgroupOf P := by rw [h]; trivial
    exact this
  obtain ⟨x, hxn, hxnot⟩ := exists_mem_notMem_of_lt
    (Group.normalizerCondition_of_isNilpotent (G := ↥P) _ hlt)
  refine ⟨x, x.2, ?_, fun hx => hxnot hx⟩
  have : x ∈ (Subgroup.normalizer (B : Set G)).subgroupOf P := by
    rw [Subgroup.subgroupOf_normalizer_eq hBP]
    exact hxn
  exact this

theorem ld_inj {J P : Type*} [Group J] [Group P] {p : ℕ} [hp : Fact p.Prime]
    (π : J →* P) (hpk : ¬ p ∣ Nat.card π.ker) (U : Subgroup J) (hU : IsPGroup p U) :
    ∀ u ∈ U, π u = 1 → u = 1 := by
  intro u hu h1
  have hk : u ∈ π.ker := h1
  obtain ⟨n, hn⟩ := hU ⟨u, hu⟩
  have hn' : u ^ (p ^ n) = 1 := congrArg Subtype.val hn
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hn')
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simpa using hi
  · exact absurd ((hi ▸ dvd_pow_self p hi0.ne').trans (Subgroup.orderOf_dvd_natCard _ hk)) hpk

theorem le_of_isPGroup_of_not_dvd_index' {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {N P : Subgroup G} [N.Normal] (hN : ¬ p ∣ N.index) (hP : IsPGroup p P) :
    P ≤ N := by
  have hQ : IsPGroup p (P.map (QuotientGroup.mk' N)) := hP.map _
  have hdvd : Nat.card (P.map (QuotientGroup.mk' N)) ∣ N.index :=
    Subgroup.card_subgroup_dvd_card _
  have h1 : Nat.card (P.map (QuotientGroup.mk' N)) = 1 := by
    rcases hQ.card_eq_or_dvd with h | h
    · exact h
    · exact absurd (h.trans hdvd) hN
  rw [Subgroup.card_eq_one, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
  exact h1

theorem lr2h2_eq_one_of_mem_inf_of_isPGroup_two_of_odd_card {G : Type*} [Group G]
    {K R : Subgroup G} (hKodd : Odd (Nat.card K)) (hR : IsPGroup 2 R)
    {x : G} (hxR : x ∈ R) (hxK : x ∈ K) : x = 1 := by
  obtain ⟨k, hk⟩ := (isPGroup_iff_orderOf_dvd_pow.mp hR) ⟨x, hxR⟩
  rw [Subgroup.orderOf_mk] at hk
  have hdvd : orderOf x ∣ Nat.card K := Subgroup.orderOf_dvd_natCard K hxK
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (hKodd.coprime_two_left.pow_left k) hk hdvd)

theorem lr_exists_orderOf_three {X : Type*} [Group X] [Finite X] {A : Subgroup X}
    (hA : IsPGroup 3 A) (hne : A ≠ ⊥) : ∃ a ∈ A, orderOf a = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : 3 ∣ Nat.card A :=
    hA.card_eq_or_dvd.resolve_left fun h => hne (Subgroup.card_eq_one.mp h)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 hdvd
  exact ⟨x, x.2, (Subgroup.orderOf_coe x).trans hx⟩

lemma map_ne_bot_of_isPGroup_two_of_odd_ker
    {U X : Type} [Group U] [Group X] {ψ : U →* X} (hodd : Odd (Nat.card ψ.ker))
    {S : Subgroup U} (hS : IsPGroup 2 S) (hSne : S ≠ ⊥) : S.map ψ ≠ ⊥ := by
  intro hbot
  rw [Subgroup.map_eq_bot_iff] at hbot
  have hdisj : S ⊓ ψ.ker = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨hxS, hxK⟩ := hx
    obtain ⟨k, hk⟩ := (isPGroup_iff_orderOf_dvd_pow.mp hS) ⟨x, hxS⟩
    rw [Subgroup.orderOf_mk] at hk
    have hdvd : orderOf x ∣ Nat.card ψ.ker := Subgroup.orderOf_dvd_natCard ψ.ker hxK
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hodd.coprime_two_left.pow_left k) hk hdvd)
  have hle : S ≤ ⊥ := by
    rw [← hdisj]
    exact fun x hx => ⟨hx, hbot hx⟩
  exact hSne (le_bot_iff.mp hle)

theorem mem_of_odd_orderOf_of_isPGroup_quotient {R : Type*} [Group R] (K : Subgroup R) [K.Normal]
    (hq : IsPGroup 2 (R ⧸ K)) {x : R} (hx : Odd (orderOf x)) : x ∈ K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp hq (x : R ⧸ K)
  have hd : orderOf (QuotientGroup.mk' K x) ∣ orderOf x := orderOf_map_dvd (QuotientGroup.mk' K) x
  have hmk : orderOf (QuotientGroup.mk' K x) = 2 ^ j := hj
  rw [hmk] at hd
  have h1 : 2 ^ j = 1 :=
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left j hx.coprime_two_right.symm) hd
  have h2 : (QuotientGroup.mk' K x) = 1 := by
    rw [← orderOf_eq_one_iff, hmk, h1]
  exact (QuotientGroup.eq_one_iff x).mp h2

open Subgroup in
theorem mem_zpowers_or_of_isCyclic {P : Type*} [Group P] [Finite P] [IsCyclic P]
    (hP : IsPGroup 2 P) (a b : P) : a ∈ zpowers b ∨ b ∈ zpowers a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (hg a)
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (hg b)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
  have hord : orderOf g = 2 ^ m := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hm
  have hdi : i.gcd (orderOf g : ℤ) ∣ 2 ^ m := by
    have := Int.gcd_dvd_right i (orderOf g : ℤ)
    rw [hord] at this ⊢
    exact_mod_cast this
  have hdj : j.gcd (orderOf g : ℤ) ∣ 2 ^ m := by
    have := Int.gcd_dvd_right j (orderOf g : ℤ)
    rw [hord] at this ⊢
    exact_mod_cast this
  obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdi
  obtain ⟨w, -, hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdj
  rcases le_total u w with h | h
  · right
    refine (zpowers_le_zpowers_iff g j i).mpr ?_ (mem_zpowers _)
    rw [hu, hw]
    exact pow_dvd_pow 2 h
  · left
    refine (zpowers_le_zpowers_iff g i j).mpr ?_ (mem_zpowers _)
    rw [hu, hw]
    exact pow_dvd_pow 2 h

theorem not_dvd_orderOf_of_isPGroup_two' {G : Type*} [Group G] {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) {T : Subgroup G} (hT : IsPGroup 2 T) : ∀ t ∈ T, ¬ q ∣ orderOf t := by
  intro t ht hdvd
  obtain ⟨j, hj⟩ := hT ⟨t, ht⟩
  have h1 : orderOf t ∣ 2 ^ j := by
    apply orderOf_dvd_of_pow_eq_one
    have := congrArg Subtype.val hj
    simpa using this
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow (hdvd.trans h1)))

theorem not_three_dvd_orderOf_of_isPGroup {G : Type} [Group G] {H : Subgroup G}
    (hH : IsPGroup 2 H) {g : G} (hg : g ∈ H) : ¬ 3 ∣ orderOf g := by
  obtain ⟨n, hn⟩ := hH ⟨g, hg⟩
  have hn' : g ^ 2 ^ n = 1 := by
    have := congrArg (Subtype.val) hn
    simpa using this
  have hdvd : orderOf g ∣ 2 ^ n := orderOf_dvd_iff_pow_eq_one.mpr hn'
  intro h3
  have h32 : 3 ∣ 2 ^ n := h3.trans hdvd
  have h32' : 3 ∣ 2 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h32
  norm_num at h32'

theorem o2_pow_eight {T : Subgroup (Equiv.Perm (Fin 5))}
    (h2 : IsPGroup 2 T) {u : Equiv.Perm (Fin 5)} (hu : u ∈ T) : u ^ 8 = 1 := by
  obtain ⟨k, hk⟩ := (isPGroup_iff_orderOf_dvd_pow.mp h2) (⟨u, hu⟩ : T)
  simp only [Subgroup.orderOf_mk] at hk
  have hord120 : orderOf u ∣ 120 := by
    have h := orderOf_dvd_natCard (G := Equiv.Perm (Fin 5)) u
    rw [Nat.card_perm] at h
    norm_num at h
    exact h
  have hcop : Nat.Coprime (orderOf u) 15 :=
    Nat.Coprime.coprime_dvd_left hk (Nat.Coprime.pow_left k (by norm_num))
  have h8 : orderOf u ∣ 8 := by
    have hmul : orderOf u ∣ 15 * 2 ^ 3 := by
      rw [show (15 : ℕ) * 2 ^ 3 = 120 by norm_num]
      exact hord120
    exact hcop.dvd_of_dvd_mul_left hmul
  exact orderOf_dvd_iff_pow_eq_one.mp h8

theorem pGroup_inf_eq_bot_of_coprime {K : Type*} [Group K] {q : ℕ} {R N : Subgroup K}
    (hR : IsPGroup q R) (hN : Nat.Coprime q (Nat.card N)) : R ⊓ N = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨k, hk⟩ := hR ⟨x, hx.1⟩
  have h1 : orderOf x ∣ q ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
  have h2 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hx.2
  have h3 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes (hN.pow_left k) h1 h2
  exact Subgroup.mem_bot.2 (orderOf_eq_one_iff.1 h3)

theorem pgroup_normalizer_strict_growth
    {G : Type*} [Group G] [Finite G] (prime : ℕ) (hprime : prime.Prime)
    (primeGroup subgroup : Subgroup G) (hpGroup : IsPGroup prime primeGroup)
    (hproper : subgroup < primeGroup) :
    subgroup < primeGroup ⊓ Subgroup.normalizer (subgroup : Set G) := by
  let : Fact prime.Prime := ⟨hprime⟩
  let : Group.IsNilpotent primeGroup := hpGroup.isNilpotent
  have hinternalProper : subgroup.subgroupOf primeGroup < ⊤ := by
    exact lt_top_iff_ne_top.mpr (fun htop =>
      hproper.not_ge (Subgroup.subgroupOf_eq_top.mp htop))
  have hinternal := Group.normalizerCondition_of_isNilpotent
    (subgroup.subgroupOf primeGroup) hinternalProper
  have hmapped := Subgroup.map_subtype_lt_map_subtype.mpr hinternal
  rw [Subgroup.map_subgroupOf_eq_of_le hproper.le,
    ← Subgroup.subgroupOf_normalizer_eq hproper.le] at hmapped
  have hnormalizerMap : Subgroup.map primeGroup.subtype
      ((Subgroup.normalizer (subgroup : Set G)).subgroupOf primeGroup) =
      primeGroup ⊓ Subgroup.normalizer (subgroup : Set G) := by
    rw [← Subgroup.inf_subgroupOf_right, Subgroup.map_subgroupOf_eq_of_le inf_le_right,
      inf_comm]
  rwa [hnormalizerMap] at hmapped

theorem q8_isPGroup : IsPGroup 2 (QuaternionGroup 2) :=
  IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)

lemma qTwoLMDivCoordInner_lift_eq_one_of_mem_ker_of_pow {L L0 : Type} [Group L] [Group L0]
    {c : L →* L0} (hc2 : IsPGroup 2 c.ker) {z : L} (hz : z ∈ c.ker) (hz3 : z ^ 3 = 1) :
    z = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hc2.exists_orderOf_eq_pow ⟨z, hz⟩
  rw [Subgroup.orderOf_mk] at hk
  have hdvd : 2 ^ k ∣ 3 := by
    rw [← hk]
    exact orderOf_dvd_iff_pow_eq_one.mpr hz3
  have hk0 : 2 ^ k = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h | h
    · exact h
    · exfalso
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, pow_zero] at h
        norm_num at h
      · have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hkpos)
        rw [h] at h2
        norm_num at h2
  have h1 : orderOf z = 1 := by rw [hk, hk0]
  exact orderOf_eq_one_iff.mp h1

open scoped commutatorElement Pointwise in
open Subgroup in
theorem r889_exists_mem_normalizer_of_lt {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {S T : Subgroup G} (hS : IsPGroup p S) (hTS : T < S) :
    ∃ x ∈ S, x ∈ normalizer (T : Set G) ∧ x ∉ T := by
  have : Group.IsNilpotent S := hS.isNilpotent
  have hlt : T.subgroupOf S < ⊤ :=
    lt_top_iff_ne_top.mpr fun h => hTS.not_ge (subgroupOf_eq_top.mp h)
  obtain ⟨x, hx, hxT⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
  rw [← subgroupOf_normalizer_eq hTS.le] at hx
  exact ⟨x, x.2, hx, hxT⟩

theorem r90e1_not_two_dvd {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {X : Subgroup G} (hXp : IsPGroup p X) (Y' : Subgroup ↥X) :
    ¬ 2 ∣ Nat.card Y' := by
  intro hdvd
  obtain ⟨m, hm⟩ := hXp.exists_card_eq
  have h1 : Nat.card Y' ∣ p ^ m := hm ▸ Subgroup.card_subgroup_dvd_card Y'
  have h2' : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (hdvd.trans h1)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2').symm

theorem rckExc_exists_ne_one_centralizer {X : Type} [Group X] [Finite X] {p : ℕ}
    [Fact p.Prime] {U D : Subgroup X} (hUp : IsPGroup p U) (hUne : U ≠ ⊥) (hDp : IsPGroup p D)
    (hDU : D ≤ Subgroup.normalizer (U : Set X)) :
    ∃ y ∈ U, y ≠ 1 ∧ y ∈ Subgroup.centralizer (D : Set X) := by
  have hB : IsPGroup p (↥(U ⊔ D)) := hUp.to_sup_of_normal_left' hDp hDU
  have hBN : U ⊔ D ≤ Subgroup.normalizer (U : Set X) := sup_le Subgroup.le_normalizer hDU
  have : (U.subgroupOf (U ⊔ D)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).2 hBN
  have : Group.IsNilpotent ↥(U ⊔ D) := hB.isNilpotent
  have hne : U.subgroupOf (U ⊔ D) ≠ ⊥ := by
    obtain ⟨u, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hUne
    intro hbot
    apply hu1
    have hmem : (⟨u, Subgroup.mem_sup_left u.2⟩ : ↥(U ⊔ D)) ∈ U.subgroupOf (U ⊔ D) := u.2
    rw [hbot, Subgroup.mem_bot] at hmem
    have h2 : ((⟨u, Subgroup.mem_sup_left u.2⟩ : ↥(U ⊔ D)) : X) = ((1 : ↥(U ⊔ D)) : X) :=
      congrArg Subtype.val hmem
    exact Subtype.ext h2
  have hW := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  obtain ⟨a, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hW
  refine ⟨(((a : ↥(U.subgroupOf (U ⊔ D) ⊓ Subgroup.center ↥(U ⊔ D))) : ↥(U ⊔ D)) : X), a.2.1,
    ?_, ?_⟩
  · intro h1
    apply ha1
    exact Subtype.ext (Subtype.ext h1)
  · refine Subgroup.mem_centralizer_iff.2 fun w hw => ?_
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 a.2.2 ⟨w, Subgroup.mem_sup_right hw⟩)

theorem s16c1g_closure_pair {G : Type*} [Group G] [Finite G] [DecidableEq G] {a b : G}
    (ha3 : a ^ 3 = 1) (hb3 : b ^ 3 = 1) (hab : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hba : b ≠ a) (hba2 : b ≠ a ^ 2) :
    IsPGroup 3 (Subgroup.closure ({a, b} : Set G)) ∧
      ¬ IsCyclic (Subgroup.closure ({a, b} : Set G)) := by
  let E := Subgroup.closure ({a, b} : Set G)
  have haE : a ∈ E := Subgroup.subset_closure (by simp)
  have hbE : b ∈ E := Subgroup.subset_closure (by simp)
  have hpair : ({a, b} : Set G).Pairwise Commute := by
    intro x hx y hy hxy
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hab.symm
    · exact absurd rfl hxy
  have : IsMulCommutative E := Subgroup.isMulCommutative_closure hpair
  have hcommE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x :=
    fun x hx y hy => setLike_mul_comm hx hy
  have h3 : ∀ x ∈ E, x ^ 3 = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ha3
      · exact hb3
    | one => simp
    | mul x y hxE hyE ihx ihy =>
      have hc : Commute x y := hcommE x hxE y hyE
      rw [Commute.mul_pow hc 3, ihx, ihy, one_mul]
    | inv x hxE ihx => rw [inv_pow, ihx, inv_one]
  refine ⟨?_, ?_⟩
  · intro g
    refine ⟨1, ?_⟩
    apply Subtype.ext
    exact h3 g.1 g.2
  · intro hcyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hg3 : g ^ 3 = 1 := by
      apply Subtype.ext
      exact h3 g.1 g.2
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hg3
    have hle : orderOf g ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have hmem : ∀ x ∈ E, x = 1 ∨ x = g.1 ∨ x = g.1 ^ 2 := by
      intro x hx
      have hxzp : (⟨x, hx⟩ : E) ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top _
      rw [mem_zpowers_iff_mem_range_orderOf] at hxzp
      obtain ⟨n, hnmem, hneq⟩ := Finset.mem_image.mp hxzp
      have hn3 : n < 3 := lt_of_lt_of_le (Finset.mem_range.mp hnmem) hle
      interval_cases n
      · left
        have h' : (⟨x, hx⟩ : E) = 1 := by rw [← hneq, pow_zero]
        exact congrArg Subtype.val h'
      · right; left
        have h' : (⟨x, hx⟩ : E) = g := by rw [← hneq, pow_one]
        exact congrArg Subtype.val h'
      · right; right
        have h' : (⟨x, hx⟩ : E) = g ^ 2 := by rw [← hneq]
        simpa using congrArg Subtype.val h'
    rcases hmem a haE with ha1' | ha_g | ha_g2
    · exact ha1 ha1'
    · rcases hmem b hbE with hb1' | hb_g | hb_g2
      · exact hb1 hb1'
      · exact hba (by rw [hb_g, ← ha_g])
      · exact hba2 (by rw [hb_g2, ← ha_g])
    · have hgeq : g.1 = a ^ 2 := by
        have hg3G : g.1 ^ 3 = 1 := by
          have := h3 g.1 g.2
          simpa using this
        have h1 : (g.1 ^ 2) ^ 2 = g.1 := by
          rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 from rfl, pow_add, hg3G, one_mul, pow_one]
        exact ((congrArg (fun t => t ^ 2) ha_g2).trans h1).symm
      rcases hmem b hbE with hb1' | hb_g | hb_g2
      · exact hb1 hb1'
      · exact hba2 (by rw [hb_g, hgeq])
      · have h' : g.1 ^ 2 = a := by
          have h1 : (a ^ 2) ^ 2 = a := by
            rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 from rfl, pow_add, ha3, one_mul, pow_one]
          exact (congrArg (fun t => t ^ 2) hgeq).trans h1
        exact hba (by rw [hb_g2, h'])

theorem s16h_e3_tt_mem_of_pow_nine {Y : Type} [Group Y]
    {X : Subgroup Y} [hN : X.Normal] (hP : IsPGroup 2 (Y ⧸ X)) {y : Y}
    (hy : y ^ 9 = 1) : y ∈ X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq9 : (QuotientGroup.mk' X y) ^ 9 = 1 := by
    rw [← map_pow, hy, map_one]
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hP) (QuotientGroup.mk' X y)
  have hdvd : orderOf (QuotientGroup.mk' X y) ∣ 9 := orderOf_dvd_of_pow_eq_one hq9
  have h2k : 2 ^ k ∣ 9 := hk ▸ hdvd
  have hcop : Nat.Coprime (2 ^ k) 9 := (by norm_num : Nat.Coprime 2 9).pow_left k
  have h1 : 2 ^ k = 1 := by
    have hg : Nat.gcd (2 ^ k) 9 = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rwa [Nat.gcd_eq_left h2k] at hg
  have hq1 : QuotientGroup.mk' X y = 1 := orderOf_eq_one_iff.mp (hk.trans h1)
  exact (QuotientGroup.eq_one_iff y).mp hq1

theorem s16k_isPGroup_top_of_sq_eq_one {W : Type} [Group W]
    (h : ∀ x : W, x ^ 2 = 1) : IsPGroup 2 (⊤ : Subgroup W) := fun x =>
  ⟨1, Subtype.ext (by simpa using h (x : W))⟩

theorem s16w_isPGroup_of_sup_of_normal {A : Type*} [Group A] {p : ℕ}
    {N P H : Subgroup A} [N.Normal] (hsup : N ⊔ P = ⊤)
    (hN : IsPGroup p ↥(N ⊓ H)) (hP : IsPGroup p ↥P) : IsPGroup p ↥H := by
  intro x
  have hxsup : (x : A) ∈ N ⊔ P := by rw [hsup]; exact Subgroup.mem_top _
  obtain ⟨n, hn, q, hq, hx⟩ := (Subgroup.mem_sup_of_normal_left (s := N) (t := P)).1 hxsup
  obtain ⟨k, hk⟩ := hP ⟨q, hq⟩
  have hqk : q ^ p ^ k = 1 := congrArg Subtype.val hk
  have hxN : (x : A) ^ p ^ k ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    show (QuotientGroup.mk' N) ((x : A) ^ p ^ k) = 1
    have hn1 : (QuotientGroup.mk' N) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [map_pow, ← hx, map_mul, hn1, one_mul, ← map_pow, hqk, map_one]
  obtain ⟨m, hm⟩ := hN ⟨(x : A) ^ p ^ k, hxN, pow_mem x.2 _⟩
  refine ⟨k + m, ?_⟩
  have hm' : ((x : A) ^ p ^ k) ^ p ^ m = 1 := congrArg Subtype.val hm
  apply Subtype.ext
  show (x : A) ^ p ^ (k + m) = 1
  rw [pow_add p k m, pow_mul]
  exact hm'

theorem s900_mem_of_odd_orderOf {X : Type*} [Group X] [Finite X] (K : Subgroup X)
    [K.Normal] (hq : IsPGroup 2 (X ⧸ K)) {g : X} (hg : Odd (orderOf g)) : g ∈ K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hq (g : X ⧸ K)
  have h1 : orderOf (g : X ⧸ K) ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  have h2 : orderOf (g : X ⧸ K) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one]; rfl
  have h3 : orderOf (g : X ⧸ K) ∣ Nat.gcd (orderOf g) (2 ^ n) := Nat.dvd_gcd h2 h1
  have hc2 : Nat.Coprime (orderOf g) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (by have := Nat.odd_iff.1 hg; omega)).symm
  have hcop : Nat.gcd (orderOf g) (2 ^ n) = 1 := Nat.Coprime.pow_right n hc2
  rw [hcop] at h3
  have : (g : X ⧸ K) = 1 := orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
  exact (QuotientGroup.eq_one_iff g).1 this

theorem stepBAction_not_three_dvd_card {X : Type*} [Group X] [Finite X] (hX : IsPGroup 2 X) :
    ¬ 3 ∣ Nat.card X := by
  obtain ⟨n, hn⟩ := hX.exists_card_eq
  rw [hn]
  intro h3
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

theorem two_join {G : Type*} [Group G] (first second : Subgroup G)
    (hfirst : IsPGroup 2 first) (hsecond : IsPGroup 2 second)
    (hcommutes : ⁅first, second⁆ = ⊥) : IsPGroup 2 ↥(first ⊔ second) := by
  exact hfirst.to_sup_of_normal_left' hsecond
    ((Subgroup.le_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes)).trans
        (Subgroup.centralizer_le_normalizer _))

theorem w85g_exists_ne_one_fixed {W : Type} [CommGroup W] [Finite W]
    (hW : Even (Nat.card W)) (T : Subgroup (MulAut W)) (hT : IsPGroup 2 T) :
    ∃ v : W, v ≠ 1 ∧ ∀ x ∈ T, x v = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hT.card_modEq_card_fixedPoints W
  have hF1 : (1 : W) ∈ MulAction.fixedPoints ↥T W := fun t => by
    show (t : MulAut W) 1 = 1
    exact map_one _
  have : Nonempty (MulAction.fixedPoints ↥T W) := ⟨⟨1, hF1⟩⟩
  have h' : Nat.card W % 2 = Nat.card (MulAction.fixedPoints ↥T W) % 2 := h
  have hFeven : Nat.card (MulAction.fixedPoints ↥T W) % 2 = 0 := by
    rw [← h']
    exact Nat.even_iff.mp hW
  have hgt : 1 < Nat.card (MulAction.fixedPoints ↥T W) := by
    by_contra hle
    have hpos : 0 < Nat.card (MulAction.fixedPoints ↥T W) := Nat.card_pos
    have : Nat.card (MulAction.fixedPoints ↥T W) = 1 := by omega
    omega
  have : Nontrivial (MulAction.fixedPoints ↥T W) := Finite.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨c, hc⟩ := exists_ne (⟨1, hF1⟩ : MulAction.fixedPoints ↥T W)
  refine ⟨c, fun h1 => hc (Subtype.ext h1), fun x hx => ?_⟩
  have := c.2 ⟨x, hx⟩
  exact this

lemma wcgapsf_injOn_of_isPGroup {G₀ G : Type} [Group G₀] [Finite G₀] [Group G]
    (α : G₀ →* G) (hodd : Odd (Nat.card ↥α.ker)) {P : Subgroup G₀}
    (hP : IsPGroup 2 P) : ∀ x ∈ P, ∀ y ∈ P, α x = α y → x = y := by
  obtain ⟨n, hn⟩ := hP.exists_card_dvd_pow
  have hcop : Nat.Coprime (Nat.card ↥α.ker) (Nat.card ↥P) :=
    Nat.Coprime.of_dvd (dvd_refl _) hn (hodd.coprime_two_right.pow_right n)
  have hinf : α.ker ⊓ P = ⊥ := (Disjoint.eq_bot (_root_.Subgroup.disjoint_of_coprime_natCard hcop))
  intro x hx y hy hxy
  have hmem : x⁻¹ * y ∈ α.ker ⊓ P :=
    Subgroup.mem_inf.mpr
      ⟨by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel],
        P.mul_mem (P.inv_mem hx) hy⟩
  rw [hinf] at hmem
  exact inv_mul_eq_one.mp (by simpa using hmem)

open Subgroup in
theorem zje_isPGroup_zpowers {X : Type*} [Group X] {d : ℕ} {u : X}
    (hdu : ∃ n : ℕ, u ^ d ^ n = 1) : IsPGroup d (zpowers u) := by
  obtain ⟨n, hn⟩ := hdu
  refine IsPGroup.of_card_dvd_pow (n := n) ?_
  rw [Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one hn

theorem zpowers_ne_bot_isPGroup_two {P : Type*} [Group P] {g : P} (hg1 : g ≠ 1)
    (hg2 : g ^ 2 = 1) : Subgroup.zpowers g ≠ ⊥ ∧ IsPGroup 2 (Subgroup.zpowers g) := by
  refine ⟨by rw [Ne, Subgroup.zpowers_eq_bot]; exact hg1, ?_⟩
  refine IsPGroup.of_card (n := 1) ?_
  rw [Nat.card_zpowers, orderOf_eq_prime hg2 hg1, pow_one]

section

open Equiv Equiv.Perm Subgroup MulAction
variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma exists_card_orbit_eq_two_pow' {P : Subgroup (Perm α)} (hP : IsPGroup 2 P) (x : α) :
    ∃ j, Nat.card (orbit P x) = 2 ^ j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := hP.exists_card_eq
  have h1 : (stabilizer P x).index ∣ Nat.card P := index_dvd_card _
  rw [index_stabilizer, hm] at h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  exact ⟨j, by rw [Nat.card_coe_set_eq, hj]⟩

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem inf_centralizer_ne_bot_of_le_normalizer {X T : Subgroup G}
    (hXT : X ≤ T) (hTX : T ≤ Subgroup.normalizer (X : Set G))
    (hT2 : IsPGroup 2 T) (hXne : X ≠ ⊥) :
    X ⊓ Subgroup.centralizer (T : Set G) ≠ ⊥ := by
  have : Group.IsNilpotent ↥T := hT2.isNilpotent
  have : (X.subgroupOf T).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hXT).mpr hTX
  have hXsubne : X.subgroupOf T ≠ ⊥ := by
    intro h
    apply hXne
    rw [← Subgroup.map_subgroupOf_eq_of_le hXT, h, Subgroup.map_bot]
  have hZ : X.subgroupOf T ⊓ Subgroup.center ↥T ≠ ⊥ :=
    Group.IsNilpotent.inf_center_ne_bot_of_normal hXsubne
  have hZmap : ((X.subgroupOf T) ⊓ Subgroup.center ↥T).map T.subtype ≠ ⊥ :=
    fun h => hZ ((Subgroup.map_eq_bot_iff_of_injective
      ((X.subgroupOf T) ⊓ Subgroup.center ↥T) T.subtype_injective).1 h)
  refine ne_bot_of_le_ne_bot hZmap ?_
  refine (Subgroup.map_inf_le (X.subgroupOf T) (Subgroup.center ↥T) T.subtype).trans
    (inf_le_inf ?_ ?_)
  · exact (Subgroup.map_subgroupOf_eq_of_le hXT).le
  · rintro y ⟨x, hx, rfl⟩
    exact Subgroup.mem_centralizer_iff.mpr fun q hq =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨q, hq⟩)

end

section

open Subgroup
variable {G : Type} [Group G]

theorem sec11d2_exists_orderOf_eq_four [Finite G] {K : Subgroup G}
    (hK : IsCyclic K) (hK2 : IsPGroup 2 K) (hcard : 2 < Nat.card K) :
    ∃ a ∈ K, orderOf a = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hK
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK2
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  have h4 : 4 ∣ Nat.card K := by
    rw [hn]
    have h2n : 2 ≤ n := by
      by_contra h
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl <;> rw [hn] at hcard <;> norm_num at hcard
    exact (pow_dvd_pow 2 h2n : 2 ^ 2 ∣ 2 ^ n)
  refine ⟨((γ ^ (orderOf γ / 4) : K) : G), (γ ^ (orderOf γ / 4)).2, ?_⟩
  rw [Subgroup.orderOf_coe]
  exact orderOf_pow_orderOf_div (by rw [hγ]; exact Nat.card_pos.ne') (by rw [hγ]; exact h4)

theorem sec34_le_of_normal_two [Finite G] {X M N : Subgroup G} [(M.subgroupOf X).Normal]
    (hO2 : ∀ K : Subgroup (↥X ⧸ M.subgroupOf X), K.Normal → IsPGroup 2 K → K = ⊥)
    (hNX : ∀ x ∈ X, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hNle : N ≤ X) (hN2 : ∀ n ∈ N, n * n = 1) :
    N ≤ M := by
  have hNn : (N.subgroupOf X).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      have := hNX g.1 g.2 n hn
      simpa using this⟩
  have hKn : ((N.subgroupOf X).map (QuotientGroup.mk' (M.subgroupOf X))).Normal :=
    hNn.map _ (QuotientGroup.mk'_surjective _)
  have hKp : IsPGroup 2 ((N.subgroupOf X).map (QuotientGroup.mk' (M.subgroupOf X))) := by
    rintro ⟨g, hg⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hg
    refine ⟨1, Subtype.ext ?_⟩
    have hy2 : y * y = 1 := Subtype.ext (hN2 y.1 (Subgroup.mem_subgroupOf.mp hy))
    have hy1 : y ^ 2 = 1 := by rw [sq]; exact hy2
    simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
    rw [← map_pow, hy1, map_one]
  intro n hn
  have hnX : n ∈ X := hNle hn
  have hmem : QuotientGroup.mk' (M.subgroupOf X) (⟨n, hnX⟩ : ↥X) ∈
      (N.subgroupOf X).map (QuotientGroup.mk' (M.subgroupOf X)) :=
    Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hn)
  rw [hO2 _ hKn hKp, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hmem)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem exists_conj_sylow_two {C P₁ P₂ : Subgroup G}
    (h₁ : P₁ ≤ C ∧ IsPGroup 2 P₁ ∧ ¬ 2 ∣ P₁.relIndex C)
    (h₂ : P₂ ≤ C ∧ IsPGroup 2 P₂ ∧ ¬ 2 ∣ P₂.relIndex C) :
    ∃ g ∈ C, ∀ x, x ∈ P₂ ↔ g⁻¹ * x * g ∈ P₁ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP₁C, hP₁p, hidx₁⟩ := h₁
  obtain ⟨hP₂C, hP₂p, hidx₂⟩ := h₂
  have hp₁ : IsPGroup 2 (P₁.subgroupOf C) :=
    hP₁p.of_equiv (Subgroup.subgroupOfEquivOfLe hP₁C).symm
  have hp₂ : IsPGroup 2 (P₂.subgroupOf C) :=
    hP₂p.of_equiv (Subgroup.subgroupOfEquivOfLe hP₂C).symm
  let S₁ : Sylow 2 ↥C := hp₁.toSylow hidx₁
  let S₂ : Sylow 2 ↥C := hp₂.toSylow hidx₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ↥C S₁ S₂
  refine ⟨g, g.2, fun x => ?_⟩
  by_cases hx : x ∈ C
  · have h1 : (⟨x, hx⟩ : ↥C) ∈ (S₂ : Subgroup ↥C) ↔ g⁻¹ * ⟨x, hx⟩ * g ∈ (S₁ : Subgroup ↥C) := by
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp [mul_assoc]
    have e1 : (⟨x, hx⟩ : ↥C) ∈ (S₂ : Subgroup ↥C) ↔ x ∈ P₂ := Subgroup.mem_subgroupOf
    have e2 : g⁻¹ * ⟨x, hx⟩ * g ∈ (S₁ : Subgroup ↥C) ↔ (g : G)⁻¹ * x * g ∈ P₁ :=
      Subgroup.mem_subgroupOf (H := P₁) (K := C) (h := g⁻¹ * ⟨x, hx⟩ * g)
    rw [← e1, h1]
    exact e2
  · have hxP₂ : x ∉ P₂ := fun h => hx (hP₂C h)
    have hxP₁ : (g : G)⁻¹ * x * g ∉ P₁ := fun h => hx (by
      have := C.mul_mem (C.mul_mem g.2 (hP₁C h)) (C.inv_mem g.2)
      simpa [mul_assoc] using this)
    exact ⟨fun h => absurd h hxP₂, fun h => absurd h hxP₁⟩

theorem exists_mem_ne_one_mem_centralizer {p : ℕ} [Fact p.Prime] {P X : Subgroup G}
    (hP : IsPGroup p P) (hXP : X ≤ P) (hnorm : P ≤ normalizer (X : Set G)) (hX : X ≠ ⊥) :
    ∃ x ∈ X, x ≠ 1 ∧ x ∈ centralizer (P : Set G) := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : (X.subgroupOf P).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hXP).mpr hnorm
  have hY : X.subgroupOf P ≠ ⊥ := by
    rw [Ne, Subgroup.subgroupOf_eq_bot, disjoint_of_le_iff_left_eq_bot hXP]
    exact hX
  obtain ⟨⟨a, haX, haZ⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hY)
  refine ⟨a, haX, fun h1 => ha1 (Subtype.ext (Subtype.ext h1)), ?_⟩
  exact Subgroup.mem_centralizer_iff.mpr fun g hg =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp haZ ⟨g, hg⟩)

theorem exists_relIndex_two_of_lt {N A : Subgroup G} (hA : IsPGroup 2 ↥A)
    (hNA : N ≤ A) (hne : N ≠ A) :
    ∃ D : Subgroup G, N ≤ D ∧ D ≤ A ∧ D.relIndex A = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := (hA.to_le hNA).exists_card_eq
  obtain ⟨b, hb⟩ := hA.exists_card_eq
  have hab : a < b := by
    have hle : a ≤ b := by
      have := Subgroup.card_le_of_le hNA
      rw [ha, hb] at this
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
    refine lt_of_le_of_ne hle fun h => hne ?_
    refine Subgroup.eq_of_le_of_card_ge hNA ?_
    rw [ha, hb, h]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨K, hK, hNK, hKA⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (n := c) (H := N) (L := A) (by rw [ha]; exact pow_dvd_pow 2 (by omega))
    (by rw [hb]; exact pow_dvd_pow 2 (Nat.le_succ c)) hNA
  refine ⟨K, hNK, hKA, ?_⟩
  have h : K.relIndex A * Nat.card ↥K = Nat.card ↥A := by
    have := Subgroup.relIndex_mul_card (H := K) (K := A)
    rwa [inf_eq_left.2 hKA] at this
  rw [hK, hb] at h
  have h' : K.relIndex A * 2 ^ c = 2 * 2 ^ c := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h'

theorem map_conj_eq_self_of_mem_pair {U L B : Subgroup G}
    (hU : IsPGroup 3 U)
    (horbit : ∀ u : ↥U, L.map (MulAut.conj (u : G)).toMonoidHom ∈
      ({L, B} : Set (Subgroup G))) :
    ∀ u : ↥U, L.map (MulAut.conj (u : G)).toMonoidHom = L := by
  classical
  let : MulAction (MulAut G) (Subgroup G) := Subgroup.pointwiseMulAction
  let : MulAction ↥U (Subgroup G) :=
    MulAction.compHom (Subgroup G) ((MulAut.conj : G →* MulAut G).comp U.subtype)
  have hsmul : ∀ (u : ↥U) (P : Subgroup G),
      u • P = P.map (MulAut.conj (u : G)).toMonoidHom := by
    intro u P
    rw [MulAction.compHom_smul_def]
    change MulAut.conj (u : G) • P = P.map (MulAut.conj (u : G)).toMonoidHom
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hsub : MulAction.orbit ↥U L ⊆ ({L, B} : Set (Subgroup G)) := by
    rintro P ⟨u, rfl⟩
    change u • L ∈ ({L, B} : Set (Subgroup G))
    rw [hsmul u L]
    exact horbit u
  have hcard2 : (MulAction.orbit ↥U L).ncard ≤ 2 := by
    refine (Set.ncard_le_ncard hsub).trans ?_
    calc ({L, B} : Set (Subgroup G)).ncard ≤ ({B} : Set (Subgroup G)).ncard + 1 :=
          Set.ncard_insert_le L {B}
      _ = 2 := by simp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨n, hn⟩ := IsPGroup.card_orbit hU L
  rw [Nat.card_coe_set_eq] at hn
  have hn0 : n = 0 := by
    by_contra h
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
    have h3n : 3 ≤ 3 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 3) h1
    omega
  have hcard1 : (MulAction.orbit ↥U L).ncard = 1 := by rw [hn, hn0, pow_zero]
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard1
  have hxL : x = L := by
    have hLmem : L ∈ MulAction.orbit ↥U L := ⟨1, by simp⟩
    rw [hx] at hLmem
    exact (Set.mem_singleton_iff.mp hLmem).symm
  rw [hxL] at hx
  intro u
  have hmem : u • L ∈ ({L} : Set (Subgroup G)) := by
    rw [← hx]
    exact ⟨u, rfl⟩
  simpa [hsmul u L] using hmem

theorem rk3_coprime_six {f : ℕ} (hf : f.Prime) (hf5 : 5 ≤ f) {E : Subgroup G}
    (hE : IsPGroup f E) : Nat.Coprime (Nat.card E) 6 := by
  have : Fact f.Prime := ⟨hf⟩
  obtain ⟨k, hk⟩ := hE.exists_card_eq
  rw [hk]
  refine Nat.Coprime.pow_left k ?_
  have h2 : Nat.Coprime f 2 := (Nat.coprime_primes hf Nat.prime_two).2 (by omega)
  have h3 : Nat.Coprime f 3 := (Nat.coprime_primes hf Nat.prime_three).2 (by omega)
  simpa using Nat.Coprime.mul_right h2 h3

omit [Finite G] in
theorem s16c4v1_bdh_three_dvd_orderOf {x : G} (hx1 : x ≠ 1)
    (hx3 : IsPGroup 3 (Subgroup.zpowers x)) : 3 ∣ orderOf x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hx3.card_eq_or_dvd
  rw [Nat.card_zpowers] at h
  rcases h with h1 | h1
  · exact absurd (orderOf_eq_one_iff.mp h1) hx1
  · exact h1

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} {z : G}

omit [Finite G] in
theorem sr629_not_mem_of_isPGroup_two (hp : p.Prime) (hp2 : p ≠ 2) {R : Subgroup G}
    (hR : IsPGroup 2 R) {z : G} (hz1 : z ≠ 1) (hzp : z ^ p = 1) : z ∉ R := by
  intro hzR
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hR ⟨z, hzR⟩
  have hk' : z ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have hdvd : p ∣ 2 ^ k := orderOf_eq_prime hzp hz1 ▸ orderOf_dvd_of_pow_eq_one hk'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

end

section

open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem u4x_eq_one_of_isPGroup {S : Subgroup Q} (hS : IsPGroup 2 S) {y : Q} (hy : y ∈ S)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hyr : y ^ r = 1) : y = 1 := by
  obtain ⟨k, hk⟩ := hS ⟨y, hy⟩
  have h1 : orderOf y ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
  have hcop : Nat.Coprime (2 ^ k) r :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hr).2 (Ne.symm hr2))
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hcop)
    (orderOf_dvd_of_pow_eq_one hyr))

omit [Finite Q] in
theorem wc820pq_eq_one_of_odd_of_two {O S : Subgroup Q} (hO : Odd (Nat.card O))
    {x : Q} (hxO : x ∈ O) (hS2 : IsPGroup 2 S) (hxS : x ∈ S) : x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hS2 ⟨x, hxS⟩
  have hk2 : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk2)
  have hxodd : Odd (orderOf x) := hO.of_dvd_nat (Subgroup.orderOf_dvd_natCard O hxO)
  rw [hj] at hxodd
  have hj0 : j = 0 := by
    rcases j with _ | j
    · rfl
    · exact absurd (Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero j⟩)
        (Nat.not_even_iff_odd.mpr hxodd)
  rw [hj0, pow_zero] at hj
  exact orderOf_eq_one_iff.mp hj

end

section

open Subgroup
variable {R : Type} [Group R]

theorem exists_central_involution' [Finite R] (hR : IsPGroup 2 R) (hnt : Nontrivial R) :
    ∃ c : R, c ∈ center R ∧ c ≠ 1 ∧ c * c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hR.center_nontrivial
  have hZ : IsPGroup 2 ↥(center R) := hR.to_subgroup _
  have hd : 2 ∣ Nat.card ↥(center R) := by
    rcases hZ.card_eq_or_dvd with h | h
    · exfalso
      have : Subsingleton ↥(center R) := Nat.card_eq_one_iff_unique.1 h |>.1
      exact not_subsingleton _ this
    · exact h
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥(center R)) 2 hd
  refine ⟨x.1, x.2, ?_, ?_⟩
  · intro h1
    have : x = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hx
    omega
  · have h2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [hx])
    have := congrArg Subtype.val h2
    simpa [pow_two] using this

end

section

open Subgroup
variable {X : Type*} [Group X] [Finite X]

theorem exists_le_map_conj {p : ℕ} [Fact p.Prime] {T E : Subgroup X}
    (hT : Nat.card T = p ^ (Nat.card X).factorization p) (hE : IsPGroup p E) :
    ∃ g : X, E ≤ T.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨P, hP⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X (Sylow.ofCard T hT) P
  refine ⟨g, hP.trans ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul, Sylow.coe_ofCard]
  rfl

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem isPGroup_zpowers_iff_exists_pow {p : ℕ} {x : X} :
    IsPGroup p (zpowers x) ↔ ∃ k : ℕ, x ^ (p ^ k) = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h ⟨x, mem_zpowers x⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  · rintro ⟨k, hk⟩ ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hy
    refine ⟨k, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]

end

section

open Subgroup
variable {Y : Type*} [Group Y] [Finite Y] {p : ℕ} [hp : Fact p.Prime]

theorem inf_centralizer_ne_bot' {S S₀ : Subgroup Y} (hSp : IsPGroup p S) (hS₀S : S₀ ≤ S)
    (hn : S ≤ normalizer (S₀ : Set Y)) (hS₀1 : S₀ ≠ ⊥) :
    S₀ ⊓ centralizer (S : Set Y) ≠ ⊥ := by
  have : Group.IsNilpotent S := hSp.isNilpotent
  have hN : (S₀.subgroupOf S).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have := (mem_normalizer_iff.mp (hn g.2) x).mp hx
    simpa [mem_subgroupOf] using this
  have hne : S₀.subgroupOf S ≠ ⊥ := by
    intro h
    apply hS₀1
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hS₀S hx⟩ : S) ∈ S₀.subgroupOf S := hx
    rw [h, mem_bot] at this
    simpa using congrArg Subtype.val this
  obtain ⟨z, hz1⟩ := (ne_bot_iff_exists_ne_one).mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  intro hbot
  apply hz1
  have hzS₀ : ((z : S) : Y) ∈ S₀ := (mem_inf.1 z.2).1
  have hzc : ((z : S) : Y) ∈ centralizer (S : Set Y) := by
    rw [mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (mem_center_iff.mp (mem_inf.1 z.2).2 ⟨y, hy⟩)
  have : ((z : S) : Y) ∈ S₀ ⊓ centralizer (S : Set Y) := ⟨hzS₀, hzc⟩
  rw [hbot, mem_bot] at this
  exact Subtype.ext (Subtype.ext this)

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem l93_inter_eq_bot {q : ℕ} (hq : q.Prime) {P N : Subgroup Y}
    (hP : IsPGroup q P) (hN : q.Coprime (Nat.card N)) : P ⊓ N = ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  obtain ⟨hxP, hxN⟩ := hx
  have h1 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hxN
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hP) ⟨x, hxP⟩
  have h2 : orderOf x = q ^ k := by simpa using hk
  have h3 : (q ^ k).Coprime (Nat.card N) := Nat.Coprime.pow_left k hN
  have : orderOf x = 1 := Nat.Coprime.eq_one_of_dvd (h2 ▸ h3) h1
  exact orderOf_eq_one_iff.mp this

end

section

open Subgroup
variable {n : ℕ}

theorem s16c11_big_orb_isPGroup {X : Subgroup (Equiv.Perm (Fin n))} (h : ∀ p ∈ X, p ^ 2 = 1) :
    IsPGroup 2 X := by
  refine IsPGroup.of_exponent_dvd_pow (n := 1) (Monoid.exponent_dvd_of_forall_pow_eq_one ?_)
  intro g
  rw [pow_one]
  exact Subtype.ext (h g g.2)

end

section

open scoped BigOperators Classical MatrixGroups Pointwise
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
theorem three_dvd_of_mem {P : Subgroup G} (hP : IsPGroup 3 P) {u : G} (hu : u ∈ P)
    (hu1 : u ≠ 1) : 3 ∣ orderOf u := by
  obtain ⟨N, hN⟩ := (IsPGroup.iff_orderOf.mp hP) ⟨u, hu⟩
  rw [Subgroup.orderOf_mk] at hN
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, pow_zero, orderOf_eq_one_iff] at hN; exact absurd hN hu1
  · rw [hN]; exact dvd_pow_self 3 h0.ne'

end

section

open scoped MatrixGroups Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem basic_isPGroup_zpowers_of_pow {p : ℕ} {x : G} {a : ℕ} (hx : x ^ p ^ a = 1) :
    IsPGroup p ↥(Subgroup.zpowers x) := by
  intro g
  refine ⟨a, ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 g.2
  apply Subtype.ext
  show (g : G) ^ p ^ a = 1
  rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem exists_conj_mem_of_isSylow {X B₁ B₂ : Subgroup G} (hle₁ : B₁ ≤ X)
    (hle₂ : B₂ ≤ X) (hp₁ : IsPGroup 3 B₁) (hp₂ : IsPGroup 3 B₂)
    (hi₁ : ¬ 3 ∣ (B₁.subgroupOf X).index) (hi₂ : ¬ 3 ∣ (B₂.subgroupOf X).index) :
    ∃ l ∈ X, ∀ x : G, x ∈ B₂ ↔ l⁻¹ * x * l ∈ B₁ := by
  have hP₁ : IsPGroup 3 ↥(B₁.subgroupOf X) :=
    hp₁.of_equiv (Subgroup.subgroupOfEquivOfLe hle₁).symm
  have hP₂ : IsPGroup 3 ↥(B₂.subgroupOf X) :=
    hp₂.of_equiv (Subgroup.subgroupOfEquivOfLe hle₂).symm
  let S₁ : Sylow 3 ↥X := hP₁.toSylow hi₁
  let S₂ : Sylow 3 ↥X := hP₂.toSylow hi₂
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq ↥X S₁ S₂
  have key : ∀ z : ↥X, z ∈ (S₂ : Subgroup ↥X) ↔
      ∃ s ∈ (S₁ : Subgroup ↥X), y * s * y⁻¹ = z := by
    intro z
    rw [← hy, Sylow.coe_subgroup_smul]
    exact Iff.rfl
  refine ⟨y, y.2, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := (key ⟨x, hle₂ hx⟩).mp (Subgroup.mem_subgroupOf.mpr hx)
    have : s = y⁻¹ * ⟨x, hle₂ hx⟩ * y := by
      rw [← hsx]
      group
    rw [this] at hs
    exact Subgroup.mem_subgroupOf.mp hs
  · intro hx
    have hxX : x ∈ X := by
      have h3 : (y : G) * ((y : G)⁻¹ * x * y) * (y : G)⁻¹ ∈ X :=
        X.mul_mem (X.mul_mem y.2 (hle₁ hx)) (X.inv_mem y.2)
      have : (y : G) * ((y : G)⁻¹ * x * y) * (y : G)⁻¹ = x := by group
      rwa [this] at h3
    have hs : (⟨(y : G)⁻¹ * x * y, hle₁ hx⟩ : ↥X) ∈ (S₁ : Subgroup ↥X) :=
      Subgroup.mem_subgroupOf.mpr hx
    have := (key ⟨x, hxX⟩).mpr ⟨_, hs, Subtype.ext (by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      group)⟩
    exact Subgroup.mem_subgroupOf.mp this

end

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

end

section

open scoped Pointwise
variable {A : Type} [Group A] [Finite A]

theorem burnsideAut_disjoint_of_odd {S H : Subgroup A} (hS : IsPGroup 2 S) (hH : Odd (Nat.card H)) :
    Disjoint S H := by
  obtain ⟨k, hk⟩ := hS.exists_card_eq
  refine Subgroup.disjoint_of_coprime_natCard ?_
  rw [hk]
  exact Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hH)

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem odd_card_of_pgroup_ne_two [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {X : Subgroup G}
    (hX : IsPGroup p X) : Odd (Nat.card X) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hX
  rw [hn]
  exact (hp.odd_of_ne_two hp2).pow

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

lemma coprime_card_three_of_isPGroup_two {Q : Subgroup G} (hQ : IsPGroup 2 Q) :
    Nat.Coprime (Nat.card Q) 3 := by
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  rw [hn]
  exact Nat.Coprime.pow_left n (by norm_num)

theorem le_of_not_two_dvd_relIndex {A B : Subgroup G} (hB : IsPGroup 2 B)
    (h : ¬ 2 ∣ A.relIndex B) : B ≤ A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 hB
  have hd := Subgroup.relIndex_dvd_card A B
  rw [hn] at hd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hj0 : j = 0 := by
    by_contra hj0
    exact h (hj ▸ dvd_pow_self 2 hj0)
  rw [hj0, pow_zero] at hj
  exact Subgroup.relIndex_eq_one.1 hj

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Subgroup G} {X : Subgroup G} {p : ℕ}

omit [Finite G] in
theorem nineThree_card_mul {S X K : Subgroup G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hS : IsPGroup 2 S) (hX : IsPGroup p X) (hSK : S ≤ K) (hXK : X ≤ K)
    (hKSX : (K : Set G) = (S : Set G) * (X : Set G)) :
    Nat.card ↥K = Nat.card ↥S * Nat.card ↥X := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS' : IsPGroup 2 (S.subgroupOf K) := hS.comap_subtype
  have hX' : IsPGroup p (X.subgroupOf K) := hX.comap_subtype
  have hdisj' : Disjoint (S.subgroupOf K) (X.subgroupOf K) :=
    IsPGroup.disjoint_of_ne 2 p (Ne.symm hp2) _ _ hS' hX'
  have hSX' : (S.subgroupOf K : Set ↥K) * (X.subgroupOf K : Set ↥K) = Set.univ := by
    ext q
    simp only [Set.mem_mul, Set.mem_univ, iff_true]
    have hq : (q : G) ∈ (S : Set G) * (X : Set G) := by
      rw [← hKSX]
      exact q.2
    obtain ⟨s, hs, x, hx, hsx⟩ := hq
    exact ⟨⟨s, hSK hs⟩, hs, ⟨x, hXK hx⟩, hx, Subtype.ext hsx⟩
  have h1 : Nat.card ↥(S.subgroupOf K) * Nat.card ↥(X.subgroupOf K) = Nat.card ↥K :=
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj' hSX').card_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSK).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXK).toEquiv] at h1
  exact h1.symm

end

section

open scoped Pointwise commutatorElement
variable {G : Type u} [Group G]

theorem exists_fixed_mem_coset' [Finite G] {D H : Subgroup G} (hD : IsPGroup 2 D)
    (hH : Odd (Nat.card H)) {v : G}
    (hinv : ∀ d ∈ D, ∀ l ∈ H, v⁻¹ * (d * (v * l) * d⁻¹) ∈ H) :
    ∃ l ∈ H, ∀ d ∈ D, d * (v * l) * d⁻¹ = v * l := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction D H :=
    { smul := fun d l => ⟨v⁻¹ * ((d : G) * (v * l) * (d : G)⁻¹), hinv d d.2 l l.2⟩
      one_smul := fun l => Subtype.ext (by
        change v⁻¹ * ((1 : G) * (v * l) * (1 : G)⁻¹) = l
        group)
      mul_smul := fun d₁ d₂ l => Subtype.ext (by
        change v⁻¹ * (((d₁ : G) * d₂) * (v * l) * ((d₁ : G) * d₂)⁻¹) =
          v⁻¹ * ((d₁ : G) * (v * (v⁻¹ * ((d₂ : G) * (v * l) * (d₂ : G)⁻¹))) * (d₁ : G)⁻¹)
        group) }
  obtain ⟨l, hl⟩ := hD.nonempty_fixed_point_of_prime_not_dvd_card H hH.not_two_dvd_nat
  refine ⟨l, l.2, fun d hd => ?_⟩
  have h : v⁻¹ * (d * (v * l) * d⁻¹) = l := congrArg Subtype.val (hl ⟨d, hd⟩)
  calc d * (v * l) * d⁻¹ = v * (v⁻¹ * (d * (v * l) * d⁻¹)) := by group
    _ = v * l := by rw [h]

theorem exists_pow_mem_of_mem_sup_pGroup {p : ℕ} {A P : Subgroup G} (hP : IsPGroup p P)
    (hPA : P ≤ Subgroup.normalizer (A : Set G)) {b : G} (hb : b ∈ A ⊔ P) :
    ∃ k : ℕ, b ^ (p ^ k) ∈ A := by
  have hb' : b ∈ ((A ⊔ P : Subgroup G) : Set G) := hb
  rw [Subgroup.coe_mul_of_right_le_normalizer_left A P hPA] at hb'
  obtain ⟨a, ha, t, ht, rfl⟩ := hb'
  have key : ∀ m : ℕ, ∃ a' ∈ A, (a * t) ^ m = a' * t ^ m := by
    intro m
    induction m with
    | zero => exact ⟨1, A.one_mem, by simp⟩
    | succ m ih =>
      obtain ⟨a', ha', hm⟩ := ih
      refine ⟨a' * (t ^ m * a * (t ^ m)⁻¹), A.mul_mem ha' ?_, ?_⟩
      · exact (Subgroup.mem_normalizer_iff.mp (hPA (P.pow_mem ht m)) a).mp ha
      · rw [pow_succ, hm, pow_succ]
        group
  obtain ⟨k, hk⟩ := hP ⟨t, ht⟩
  have hk' : t ^ (p ^ k) = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨a', ha', h⟩ := key (p ^ k)
  refine ⟨k, ?_⟩
  rw [h, hk', mul_one]
  exact ha'

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

theorem eq_one_of_mem_pGroup_sq_eq_one
    {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    (H : Subgroup G) (hHp : IsPGroup p ↥H) {d : G} (hd : d ∈ H) (hdsq : d ^ 2 = 1) :
    d = 1 := by
  have hpow : orderOf (⟨d, hd⟩ : H) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    exact Subtype.ext (by simpa using hdsq)
  rcases (IsPGroup.iff_orderOf (p := p) (G := H)).1 hHp (⟨d, hd⟩ : H) with ⟨k, hk⟩
  have hk_dvd : p ^ k ∣ 2 := by simpa [hk] using hpow
  have hk_zero : k = 0 := by
    cases k with
    | zero =>
        rfl
    | succ k =>
        exfalso
        have hpdvd : p ∣ 2 := by
          exact dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) hk_dvd
        have hp_eq_two : p = 2 := by
          exact (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp hpdvd
        exact hpodd hp_eq_two
  have hord : orderOf (⟨d, hd⟩ : H) = 1 := by
    simpa [hk_zero] using hk
  have htriv : (⟨d, hd⟩ : H) = 1 := orderOf_eq_one_iff.mp hord
  exact congrArg Subtype.val htriv

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem exists_iterate_eq_one_of_isPGroup {S : Subgroup G} (hS : IsPGroup p S) {x : G} (hx : x ∈ S)
    {y : G} (hy : y ∈ S) : ∃ n : ℕ, (fun z => z⁻¹ * x * z * x⁻¹)^[n] y = 1 := by
  obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries S).1 hS.isNilpotent
  refine ⟨c, ?_⟩
  have hmem : ∀ n, (fun z => z⁻¹ * x * z * x⁻¹)^[n] y ∈ S.lowerCentralSeries n := by
    intro n
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Subgroup.lowerCentralSeries_succ]
      have := Subgroup.commutator_mem_commutator (inv_mem ih) hx
      simpa [commutatorElement_def] using this
  have := hmem c
  rwa [hc, Subgroup.mem_bot] at this

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_pow_mem_of_mem_sup_of_le_normalizer {p : ℕ} {V C : Subgroup G}
    (hV : IsPGroup p V) (hVC : V ≤ Subgroup.normalizer (C : Set G)) {u : G} (hu : u ∈ V ⊔ C) :
    ∃ e : ℕ, u ^ p ^ e ∈ C := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right V C hVC] at hu
  obtain ⟨v, hv, c, hc, rfl⟩ := hu
  obtain ⟨e, he⟩ := hV ⟨v, hv⟩
  have hve : v ^ p ^ e = 1 := by simpa using congrArg Subtype.val he
  have key : ∀ n : ℕ, ∃ c' ∈ C, (v * c) ^ n = v ^ n * c' := by
    intro n
    induction n with
    | zero => exact ⟨1, C.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨c', hc', hn⟩ := ih
      refine ⟨v⁻¹ * c' * v * c, C.mul_mem ?_ hc, ?_⟩
      · have := (Subgroup.mem_normalizer_iff.mp (hVC (V.inv_mem hv)) c').mp hc'
        simpa using this
      · rw [pow_succ, hn, pow_succ]
        group
  obtain ⟨c', hc', hn⟩ := key (p ^ e)
  exact ⟨e, by rw [hn, hve, one_mul]; exact hc'⟩

theorem not_isPGroup_two_of_perfect {H : Subgroup G} (hperf : (⁅H, H⁆ : Subgroup G) = H)
    (hne : H ≠ ⊥) : ¬ IsPGroup 2 H := by
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsPerfect H := Subgroup.isPerfect_iff.mpr hperf
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
  have : Group.IsNilpotent H := h2.isNilpotent
  exact Group.IsPerfect.not_isSolvable H (inferInstance : Group.IsSolvable H)

end

section

open scoped commutatorElement
variable {GroupType : Type groupUniverse} [Group GroupType] [Finite GroupType]

theorem pGroup_coatom_normal (prime : ℕ) (prime_prime : prime.Prime)
    (pgroup : IsPGroup prime GroupType)
    (maximal : Subgroup GroupType) (coatom : IsCoatom maximal) : maximal.Normal := by
  let : Fact prime.Prime := ⟨prime_prime⟩
  let := pgroup.isNilpotent
  exact Subgroup.NormalizerCondition.normal_of_coatom maximal Group.normalizerCondition_of_isNilpotent coatom

end

section

open scoped commutatorElement
variable {L : Type} [Group L]

theorem S36_isPGroup_mono {H K : Subgroup L} (hK : IsPGroup 2 K) (hHK : H ≤ K) : IsPGroup 2 H := by
  intro g
  obtain ⟨k, hk⟩ := hK ⟨g, hHK g.2⟩
  exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩

end

section

open scoped commutatorElement
variable {Q : Type*} [Group Q]

theorem cC_eq_one_of_zpow_odd (hQ : IsPGroup 2 Q) {x : Q} {m : ℤ}
    (hm : Odd m) (hx : x ^ m = 1) : x = 1 := by
  obtain ⟨n, hn⟩ := hQ x
  have h1 : orderOf x ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  have h2 : (orderOf x : ℤ) ∣ m := orderOf_dvd_iff_zpow_eq_one.2 hx
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  by_contra hne
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hne (orderOf_eq_one_iff.1 (by rw [hj]; rfl))
  have h3 : (2 : ℤ) ∣ m := by
    refine dvd_trans ?_ h2
    rw [hj]
    rcases j with _ | j'
    · exact absurd rfl hj0
    · exact ⟨2 ^ j', by push_cast; ring⟩
  exact (Int.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h3)

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

end

section

variable {G : Type*} [Group G]

theorem isPGroup_three_closure_pair {a b : G} (ha : a ^ 3 = 1)
    (hb : b ^ 3 = 1) (hab : Commute a b) :
    IsPGroup 3 (Subgroup.closure ({a, b} : Set G)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set P : Subgroup G := Subgroup.closure ({a, b} : Set G)
  have haP : a ∈ P := Subgroup.subset_closure (Set.mem_insert _ _)
  have hbP : b ∈ P :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hpair : ({a, b} : Set G).Pairwise Commute := by
    rw [Set.pairwise_pair]
    exact fun _ => ⟨hab, hab.symm⟩
  have : IsMulCommutative P := Subgroup.isMulCommutative_closure hpair
  let : CommGroup P := IsMulCommutative.instCommGroup
  let a' : P := ⟨a, haP⟩
  let b' : P := ⟨b, hbP⟩
  have ha' : a' ^ 3 = 1 := by ext; simpa using ha
  have hb' : b' ^ 3 = 1 := by ext; simpa using hb
  let Q : Subgroup P := Subgroup.closure ({a', b'} : Set P)
  have hQ : Q = ⊤ := by
    apply Subgroup.map_injective P.subtype_injective
    simp [Q, a', b', MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype, P]
  intro z
  have hz3 : z ^ 3 = 1 := by
    have hzQ : z ∈ Q := by rw [hQ]; exact Subgroup.mem_top z
    obtain ⟨m, n, hmn⟩ := (Subgroup.mem_closure_pair (x := a') (y := b') (z := z)).mp hzQ
    have hma : (a' ^ m) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha', one_zpow]
    have hnb : (b' ^ n) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb', one_zpow]
    rw [← hmn, (Commute.all (a' ^ m) (b' ^ n)).mul_pow, hma, hnb, mul_one]
  refine ⟨1, ?_⟩
  simpa using hz3

end

section

variable {G : Type*} [Group G] [Finite G]

theorem exists_mem_conj_mem_of_coprime_relIndex {p : ℕ} [Fact p.Prime]
    {R A B : Subgroup G} (hAp : IsPGroup p A) (hA : Nat.Coprime p (A.relIndex R))
    (hBR : B ≤ R) (hBp : IsPGroup p B) :
    ∃ r ∈ R, ∀ y ∈ B, r⁻¹ * y * r ∈ A := by
  let SA : Sylow p R := (hAp.comap_subtype (K := R)).toSylow
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hA)
  obtain ⟨X, hX⟩ := (hBp.comap_subtype (K := R)).exists_le_sylow
  obtain ⟨r, hr⟩ := MulAction.exists_smul_eq R X SA
  refine ⟨((r⁻¹ : R) : G), (r⁻¹ : R).2, fun y hy => ?_⟩
  have hmem : MulAut.conj r • (⟨y, hBR hy⟩ : R) ∈ ((r • X : Sylow p R) : Subgroup R) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _
      (hX (show (⟨y, hBR hy⟩ : R) ∈ B.comap R.subtype from hy))
  rw [hr] at hmem
  have hA' : ((MulAut.conj r • (⟨y, hBR hy⟩ : R) : R) : G) ∈ A := hmem
  simpa [MulAut.smul_def, MulAut.conj_apply] using hA'

theorem exists_ne_one_central_of_pgroup {P : Subgroup G} (hP : IsPGroup 2 P) (hne : P ≠ ⊥) :
    ∃ s ∈ P, s ≠ 1 ∧ ∀ s' ∈ P, s * s' = s' * s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hne
  have : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨s, hs⟩ := exists_ne (1 : Subgroup.center P)
  refine ⟨(s.1 : G), s.1.2, fun h => hs ?_, fun s' hs' => ?_⟩
  · exact Subtype.ext (Subtype.ext h)
  · exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp s.2 ⟨s', hs'⟩)).symm

theorem lit_exists_normalizer_gt {S N : Subgroup G} (hS : IsPGroup 2 S) (hNS : N ≤ S)
    (hne : N ≠ S) : ∃ s ∈ S, s ∉ N ∧ s ∈ Subgroup.normalizer (N : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent S := hS.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := S)
  have hlt : N.subgroupOf S < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hne (le_antisymm hNS fun x hx => ?_)
    have : (⟨x, hx⟩ : S) ∈ N.subgroupOf S := htop ▸ Subgroup.mem_top _
    exact this
  obtain ⟨s, hs, hsN⟩ := exists_mem_notMem_of_lt (hnc _ hlt)
  refine ⟨(s : G), s.property, hsN, ?_⟩
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have hs' := Subgroup.mem_normalizer_iff.mp hs
  constructor
  · intro hh
    have h1 := (hs' ⟨h, hNS hh⟩).mp hh
    exact h1
  · intro hh
    have hhS : h ∈ S := by
      have h2 := S.mul_mem (S.mul_mem (S.inv_mem s.property) (hNS hh)) s.property
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h2
    exact (hs' ⟨h, hhS⟩).mpr hh

end

section

variable {G : Type*} {K : Type*} [Group G] [Group K]

theorem odd_kernel_two_subgroup_injective (hom : G →* K)
    (hodd : Odd (Nat.card hom.ker)) (subgroup : Subgroup G)
    (hpgroup : IsPGroup 2 subgroup) : Function.Injective (hom.comp subgroup.subtype) := by
  let restricted := hom.comp subgroup.subtype
  apply restricted.ker_eq_bot_iff.mp
  apply restricted.ker.eq_bot_iff_forall.mpr
  intro element hmem
  by_contra hne
  have hambientNe : (element : G) ≠ 1 := by
    intro heq
    exact hne (Subtype.ext heq)
  have hdiv : 2 ∣ orderOf (element : G) := by
    rw [Subgroup.orderOf_coe]
    exact hpgroup.dvd_orderOf hne
  exact hodd.not_two_dvd_nat (hdiv.trans (hom.ker.orderOf_dvd_natCard hmem))

end

section

variable {G : Type} [Group G]

theorem sec31_isPGroup_subgroupOf {S J : Subgroup G} (hS : IsPGroup 2 S) :
    IsPGroup 2 (S.subgroupOf J) :=
  hS.comap_subtype

theorem stepC_isPGroup_subgroupOf {p : ℕ} {H K : Subgroup G} (hH : IsPGroup p H) :
    IsPGroup p ↥(H.subgroupOf K) :=
  hH.comap_of_injective K.subtype K.subtype_injective

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_of_mem_two_and_coprime {P N : Subgroup G} (hP : IsPGroup 2 P)
    (hN : Nat.Coprime 2 (Nat.card N)) {x : G} (hxP : x ∈ P) (hxN : x ∈ N) : x = 1 := by
  obtain ⟨j, hj⟩ := hP ⟨x, hxP⟩
  have h1 : x ^ 2 ^ j = 1 := by simpa using congrArg Subtype.val hj
  have h2 : orderOf x ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one h1
  have h3 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hxN
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left j hN) h2 h3)

end

section

variable {M : Type*} [Group M]

end

end

end CFSG

end

namespace CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb.OmegaPlusCell

public theorem isCyclic_of_pGroup_le {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH : ¬ p ^ 2 ∣ Nat.card H) {Q : Subgroup G} (hQH : Q ≤ H)
    (hQ : IsPGroup p Q) : IsCyclic Q := by
  have hQ' : IsPGroup p (Q.subgroupOf H) := by
    intro g
    obtain ⟨m, hm⟩ := hQ (⟨(g.1 : G), g.2⟩ : Q)
    exact ⟨m, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hm))⟩
  have hc := isCyclic_of_pGroup_of_not_sq_dvd hp hH hQ'
  exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hQH).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hQH).surjective

end CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb.OmegaPlusCell

namespace CFSG.LocalAnalysis.EvenBN.TwoF4
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem card_map_mk'_of_isPGroup (O : Subgroup X) [O.Normal] (hO : Odd (Nat.card O))
    {Q : Subgroup X} (hQ : IsPGroup 2 Q) :
    Nat.card (Q.map (QuotientGroup.mk' O)) = Nat.card Q := by
  have hinj := injective_mk'_comp_of_isPGroup O hO hQ
  have hr : ((QuotientGroup.mk' O).comp Q.subtype).range = Q.map (QuotientGroup.mk' O) := by
    rw [MonoidHom.range_comp, range_subtype]
  rw [← hr]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

end CFSG.LocalAnalysis.EvenBN.TwoF4

namespace CFSG.BenderSuzuki.PFchapter2

public theorem chapter2_claim16_disjoint_of_card_three_of_not_le
    {G : Type*} [Group G] [Finite G] (A B : Subgroup G)
    (hAcard : Nat.card A = 3) (hnot : ¬ A ≤ B) :
    Disjoint A B := by
  rw [disjoint_iff_inf_le]
  let K : Subgroup A := (A ⊓ B).subgroupOf A
  have : Fact (Nat.card A).Prime := ⟨by simpa [hAcard] using Nat.prime_three⟩
  rcases K.eq_bot_or_eq_top_of_prime_card with hK | hK
  · intro x hx
    have hxK : (⟨x, hx.1⟩ : A) ∈ K := hx
    rw [hK] at hxK
    simpa using hxK
  · exfalso
    apply hnot
    intro x hxA
    have hxK : (⟨x, hxA⟩ : A) ∈ K := by rw [hK]; trivial
    exact hxK.2

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.StandardType.LieKnownR2.PSL

public theorem lr2h2_le_of_isPGroup_le_sup_of_odd_central {G : Type*} [Group G]
    {K R S : Subgroup G} [K.Normal] (hKc : K ≤ Subgroup.center G) (hKodd : Odd (Nat.card K))
    (hR : IsPGroup 2 R) (hS : IsPGroup 2 S) (hSR : S ≤ R ⊔ K) : S ≤ R := by
  intro g hgS
  obtain ⟨j, hj⟩ := hS ⟨g, hgS⟩
  have hgj : g ^ 2 ^ j = 1 := by simpa using congrArg Subtype.val hj
  obtain ⟨r, hrR, z, hzK, hrz⟩ := (Subgroup.mem_sup_of_normal_right (s := R) (t := K)).mp (hSR hgS)
  have hcomm : Commute r z := Subgroup.mem_center_iff.mp (hKc hzK) r
  have hpow : (r * z) ^ 2 ^ j = r ^ 2 ^ j * z ^ 2 ^ j := hcomm.mul_pow _
  have hrp : r ^ 2 ^ j * z ^ 2 ^ j = 1 := by rw [← hpow, hrz, hgj]
  have hzpowR : z ^ 2 ^ j ∈ R := by
    have hz : z ^ 2 ^ j = (r ^ 2 ^ j)⁻¹ := eq_inv_of_mul_eq_one_right hrp
    rw [hz]
    exact R.inv_mem (R.pow_mem hrR _)
  have hzpowK : z ^ 2 ^ j ∈ K := K.pow_mem hzK _
  have hzpow1 : z ^ 2 ^ j = 1 :=
    lr2h2_eq_one_of_mem_inf_of_isPGroup_two_of_odd_card hKodd hR hzpowR hzpowK
  have hz1 : z = 1 := by
    have hdvd1 : orderOf z ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one hzpow1
    have hdvd2 : orderOf z ∣ Nat.card K := Subgroup.orderOf_dvd_natCard K hzK
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hKodd.coprime_two_left.pow_left j) hdvd1 hdvd2)
  rw [← hrz, hz1, mul_one]
  exact hrR

end CFSG.StandardType.LieKnownR2.PSL
