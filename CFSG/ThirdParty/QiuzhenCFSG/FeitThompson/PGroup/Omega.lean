module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian

namespace CFSG
end CFSG
open CFSG

open scoped IsMulCommutative

/-- The Omega subgroup. -/
@[expose]
public def CFSG.omega (G : Type*) [Group G] {p : ℕ} (k : ℕ) : Subgroup G :=
  Subgroup.closure {x : G | x ^ (p ^ k) = 1}

/-- The first omega subgroup `Ω₁(G)` with respect to the prime `p`. -/
public abbrev CFSG.omega₁ (G : Type*) [Group G] {p : ℕ} : Subgroup G :=
  omega (G := G) (p := p) 1

public theorem CFSG.omega_characteristic (G : Type*) [Group G] {p : ℕ} (k : ℕ) :
    (omega (G := G) (p := p) k).Characteristic := by
  classical
  -- `omega` is defined by a group-theoretic property stable under automorphisms.
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  let S : Set G := {x : G | x ^ (p ^ k) = 1}
  have hS : (fun x : G => φ x) '' S = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ^ (p ^ k) = 1 := by simpa [S] using hy
      have : (φ y) ^ (p ^ k) = 1 := by
        simpa using congrArg φ.toMonoidHom hy'
      simpa [S] using this
    · intro hx
      refine ⟨φ.symm x, ?_, by simp⟩
      have hx' : x ^ (p ^ k) = 1 := by simpa [S] using hx
      have : (φ.symm x) ^ (p ^ k) = 1 := by
        simpa using congrArg φ.symm.toMonoidHom hx'
      simpa [S] using this
  calc
    (omega (G := G) (p := p) k).map φ.toMonoidHom
        = (Subgroup.closure S).map φ.toMonoidHom := by simp [omega, S]
    _ = Subgroup.closure ((fun x : G => φ x) '' S) := by
          simpa using (MonoidHom.map_closure (f := φ.toMonoidHom) S)
    _ = Subgroup.closure S := by simp [hS]
    _ = omega (G := G) (p := p) k := by simp [omega, S]

public theorem CFSG.omega₁_characteristic (G : Type*) [Group G] {p : ℕ} :
    (omega₁ (G := G) (p := p)).Characteristic := by
  simpa [omega₁] using (omega_characteristic (G := G) (p := p) 1)

public lemma CFSG.elementaryAbelian_le_omega₁ {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    [IsElementaryAbelian p E] : E ≤ omega₁ (G := G) (p := p) := by
  intro x hx
  rw [omega₁, omega]
  exact Subgroup.subset_closure (by
    simpa [pow_one] using elemPow_eq_one_of_isElementaryAbelian x hx)

public theorem CFSG.omega₁_map_subtype_ne_bot {G : Type*} [Group G] [Finite G] (M : Subgroup G) (p : ℕ)
    [Fact p.Prime] (hp_dvd : p ∣ Nat.card (↥M)) :
    (omega₁ (G := (↥M)) (p := p)).map M.subtype ≠ ⊥ := by
  classical
  let : Fintype (↥M) := Fintype.ofFinite (↥M)
  have hp_dvd' : p ∣ Fintype.card (↥M) := by
    simpa [Nat.card_eq_fintype_card] using hp_dvd
  obtain ⟨x, hx_order⟩ := _root_.exists_prime_orderOf_dvd_card (G := (↥M)) p hp_dvd'
  have hx_ne_one : x ≠ (1 : ↥M) := by
    intro hx
    have : 1 = p := by simpa [hx] using hx_order
    exact (Fact.out : p.Prime).ne_one this.symm
  have hx_pow : x ^ p = 1 := by
    simpa [hx_order] using pow_orderOf_eq_one x
  have hx_mem : x ∈ omega₁ (G := (↥M)) (p := p) := by
    change x ∈ Subgroup.closure {y : ↥M | y ^ (p ^ 1) = 1}
    refine Subgroup.subset_closure ?_
    simpa [pow_one] using hx_pow
  have hx_mem_map : (M.subtype x) ∈ (omega₁ (G := (↥M)) (p := p)).map M.subtype :=
    Subgroup.mem_map_of_mem M.subtype hx_mem
  intro hbot
  have hx1 : M.subtype x = 1 := by
    have : M.subtype x ∈ (⊥ : Subgroup G) := by simpa [hbot] using hx_mem_map
    simpa using this
  have : x = 1 := by
    apply Subtype.ext
    simpa using hx1
  exact hx_ne_one this

namespace CFSG.Wreathed.SimpleOddIndexQuotient
universe u

public theorem Sylow_le_normal_of_odd_index {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hindex : Odd N.index) (S : Sylow 2 G) :
    (S : Subgroup G) ≤ N := by
  let Q := S.mapSurjective (QuotientGroup.mk'_surjective N)
  have hQ : (Q : Subgroup (G ⧸ N)) = ⊥ := by
    apply (Subgroup.eq_bot_iff_card _).mpr
    exact Q.isPGroup.card_eq_or_dvd.resolve_right (fun h => hindex.not_two_dvd_nat
      ((Subgroup.index_eq_card N).symm ▸ h.trans (Subgroup.card_subgroup_dvd_card _)))
  rw [Sylow.coe_mapSurjective, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hQ
  exact hQ

end CFSG.Wreathed.SimpleOddIndexQuotient

namespace CFSG.HardMathSupport.Solomon.LocalBalance
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Prop51Ns.exists_normalized_sylow_aux [Finite G] {H A : Subgroup G} (hA3 : IsPGroup 3 A)
    (hAH : A ≤ Subgroup.normalizer (H : Set G)) :
    ∃ S : Subgroup G, S ≤ H ∧ Nat.card S = 3 ^ (Nat.card H).factorization 3 ∧
      ∀ a ∈ A, ∀ s ∈ S, a * s * a⁻¹ ∈ S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ : A →* MulAut H := (Subgroup.normalizerMonoidHom H).comp (Subgroup.inclusion hAH)
  let _ : MulDistribMulAction A H := MulDistribMulAction.compHom H φ
  obtain ⟨S, hS⟩ := hA3.nonempty_fixed_point_of_prime_not_dvd_card (α := Sylow 3 H)
    (not_dvd_card_sylow 3 H)
  refine ⟨(S : Subgroup H).map H.subtype, Subgroup.map_subtype_le _, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective H.subtype_injective]
    exact Sylow.card_eq_multiplicity S
  · intro a ha s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have h1 : (⟨a, ha⟩ : A) • S = S := hS ⟨a, ha⟩
    have h2 : (⟨a, ha⟩ : A) • (S : Subgroup H) = S := by
      have := congrArg (fun T : Sylow 3 H => (T : Subgroup H)) h1
      exact this
    have h3 : φ ⟨a, ha⟩ t ∈ (S : Subgroup H) := by
      rw [← h2]
      exact Subgroup.smul_mem_pointwise_smul _ _ _ ht
    refine ⟨_, h3, ?_⟩
    simp [φ]

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.Assembly.Dichotomy
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.Assembly.Dichotomy.tt_exists_map_conj_le_sylow (S : Sylow 2 G) {P : Subgroup G} (hP : IsPGroup 2 P) :
    ∃ g : G, P.map (MulAut.conj g⁻¹).toMonoidHom ≤ S := by
  obtain ⟨T, hPT⟩ := hP.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G T S
  refine ⟨h⁻¹, ?_⟩
  rw [inv_inv]
  rintro _ ⟨x, hx, rfl⟩
  rw [← hh, Sylow.coe_subgroup_smul]
  exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj h) _ (hPT hx)

end CFSG.Assembly.Dichotomy

namespace CFSG.SectionRank
variable {J : Type*} [Group J] [Finite J]

public theorem sylow_isCyclic_of_not_sq_dvd {r : ℕ} [hr : Fact r.Prime] (h : ¬ r ^ 2 ∣ Nat.card J)
    (P : Sylow r J) : IsCyclic (P : Subgroup J) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup
  have hdvd : r ^ k ∣ Nat.card J := hk ▸ Subgroup.card_subgroup_dvd_card _
  have hk1 : k ≤ 1 := by
    by_contra hk1
    push Not at hk1
    exact h ((pow_dvd_pow r hk1).trans hdvd)
  interval_cases k
  · rw [pow_zero] at hk
    have : Subsingleton (P : Subgroup J) := (Nat.card_eq_one_iff_unique.1 hk).1
    exact isCyclic_of_subsingleton
  · rw [pow_one] at hk
    exact isCyclic_of_prime_card hk

end CFSG.SectionRank

namespace CFSG.Quasithin.G11.P4SL34

end CFSG.Quasithin.G11.P4SL34

section

public theorem CFSG.omega₁_map_subtype_normal_of_normal
    {R : Type*} [Group R] {p : ℕ} {A : Subgroup R} [A.Normal] :
    ((omega₁ (G := A) (p := p)).map A.subtype).Normal := by
  let Ωsub : Subgroup A := omega₁ (G := A) (p := p)
  have : Ωsub.Characteristic := by
    simpa [Ωsub] using (omega₁_characteristic (G := A) (p := p))
  simpa [Ωsub] using (inferInstance : (Ωsub.map A.subtype).Normal)

end

namespace CFSG.RankThree.Asc83Table
open Subgroup
open scoped commutatorElement
variable {L : Type*} [Group L]

public theorem _root_.CFSG.RankThree.PartOne.Sec9B.isElementaryAbelian_iff_forall {p : ℕ} {A : Subgroup L} :
    IsElementaryAbelian p A ↔ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ a ∈ A, a ^ p = 1 := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => ?_, fun a ha => elemPow_eq_one_of_isElementaryAbelian a ha⟩
    have := mul_comm' (⟨a, ha⟩ : A) ⟨b, hb⟩
    exact congrArg Subtype.val this
  · rintro ⟨h₁, h₂⟩
    exact
      { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (h₁ a a.2 b b.2)⟩⟩
        exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun a =>
          Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact h₂ a a.2) }

end CFSG.RankThree.Asc83Table

namespace CFSG.EvenSporadicStandard.ThStd.SylowEnd
open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16t3_card_sup_mul_card_inf_of_le_normalizer {H K : Subgroup G} (hH : H ≤ normalizer (K : Set G)) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have hN1 : (K.subgroupOf H).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hH
  have hN2 : (K.subgroupOf (H ⊔ K)).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hH
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H K hH
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf (H ⊔ K))
  have h3 : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [← inf_subgroupOf_right K H, inf_comm]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv
  have h4 : Nat.card ↥(K.subgroupOf (H ⊔ K)) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)).toEquiv
  have h5 : Nat.card (↥H ⧸ K.subgroupOf H) = Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) :=
    Nat.card_congr e.toEquiv
  rw [h3] at h1
  rw [h4] at h2
  rw [h2, h1, ← h5]
  ring

end CFSG.EvenSporadicStandard.ThStd.SylowEnd

namespace CFSG
open Subgroup
variable {Y : Type*} [Group Y] [Finite Y] {p : ℕ} [hp : Fact p.Prime]

public theorem sylow_inf_ne_bot_of_dvd (P : Sylow p Y) {K : Subgroup Y} [K.Normal]
    (hKp : p ∣ Nat.card K) : (P : Subgroup Y) ⊓ K ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hKp
  have hxp : IsPGroup p (zpowers (x : Y)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx, pow_one]
  obtain ⟨T, hT⟩ := hxp.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Y P T
  have hxg := hT (mem_zpowers (x : Y))
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxg
  have hxg' : g⁻¹ * (x : Y) * g ∈ (P : Subgroup Y) := by
    simpa [MulAut.smul_def, mul_assoc] using hxg
  intro hbot
  have hK : g⁻¹ * (x : Y) * g ∈ K := by simpa using ‹K.Normal›.conj_mem (x : Y) x.2 g⁻¹
  have h1 : g⁻¹ * (x : Y) * g ∈ (P : Subgroup Y) ⊓ K := ⟨hxg', hK⟩
  rw [hbot, Subgroup.mem_bot] at h1
  have h2 : (x : Y) = 1 := by
    have := congrArg (fun y => g * y * g⁻¹) h1
    simpa [mul_assoc] using this
  rw [show x = 1 from Subtype.ext h2, orderOf_one] at hx
  exact hp.out.one_lt.ne hx

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem ggIsPGroup_zpowers {g : G} (hg : g ^ p = 1) :
    IsPGroup p (zpowers g) :=
  IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hg)

end CFSG

namespace CFSG.GH72
open Subgroup
variable {X : Type*} [Group X] [Finite X]

public theorem _root_.CFSG.ABGTheoremB.odd_card_of_isPGroup_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {Q : Subgroup X}
    (hQ : IsPGroup p Q) : Odd (Nat.card Q) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  rw [hn]
  exact (hp.odd_of_ne_two hp2).pow

end CFSG.GH72

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem orderOf_eq_of_isConj_class {G : Type} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc]
  simpa [MulAut.conj_apply] using (MulEquiv.orderOf_eq (MulAut.conj c) a).symm

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.CGT.T75Q

public theorem _root_.CFSG.ComponentClassification.AschbacherStrongEmbedding.exists_fixed_of_involutive_odd_card {α : Type*} [Finite α] (f : α → α) (hf : ∀ a, f (f a) = a)
    (hodd : Odd (Nat.card α)) : ∃ a, f a = a := by
  classical
  have := Fintype.ofFinite α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf' : Function.Involutive f := hf
  let π : Equiv.Perm α := hf'.toPerm f
  have h2 : π ^ 2 ^ 1 = 1 := by
    ext a
    simp [pow_two, π, hf]
  have hn : ¬ 2 ∣ Fintype.card α := by
    rw [← Nat.card_eq_fintype_card, ← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hodd
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hn h2
  exact ⟨a, ha⟩

end CFSG.CGT.T75Q

namespace CFSG.HardMathSupport.GuralnickMalle
open scoped commutatorElement
open Module
variable {K : Type} [Field K]

end CFSG.HardMathSupport.GuralnickMalle

namespace CFSG.RankThree.GF2n.Smith81.S81Z

end CFSG.RankThree.GF2n.Smith81.S81Z

namespace CFSG.LocalAnalysis.SymplecticFourStandard.FullCenter
open Subgroup
open scoped Matrix Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.nine3_B_card_sup_mul_card_inf_of_le_normalizer [Finite G] (H K : Subgroup G) (hK : K ≤ normalizer (H : Set G)) :
    Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K := by
  have := normal_subgroupOf_of_le_normalizer hK
  have := normal_subgroupOf_sup_of_le_normalizer hK
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient K H hK
  have h1 := card_eq_card_quotient_mul_card_subgroup (H.subgroupOf K)
  have h2 := card_eq_card_quotient_mul_card_subgroup (H.subgroupOf (K ⊔ H))
  have h3 : Nat.card (H.subgroupOf K) = Nat.card (H ⊓ K : Subgroup G) := by
    rw [← inf_subgroupOf_right]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv
  have h4 : Nat.card (H.subgroupOf (K ⊔ H)) = Nat.card H :=
    Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv
  have h5 : Nat.card (↥K ⧸ H.subgroupOf K) = Nat.card (↥(K ⊔ H) ⧸ H.subgroupOf (K ⊔ H)) :=
    Nat.card_congr e.toEquiv
  rw [sup_comm, h2, h4, ← h5, h1, h3]
  ring

end CFSG.LocalAnalysis.SymplecticFourStandard.FullCenter

namespace CFSG.CGT.T75B
open scoped commutatorElement
variable {P : Type*} [Group P]

public theorem mem_smul_sylow {g : P} {S : Sylow 2 P} {z : P} :
    z ∈ ((g • S : Sylow 2 P) : Subgroup P) ↔ g⁻¹ * z * g ∈ (S : Subgroup P) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end CFSG.CGT.T75B

namespace CFSG.Walter
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutatorElement_mul_right_of_commute {x b d : G} (h : Commute d x) :
    ⁅x, b * d⁆ = ⁅x, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc x * (b * d) * x⁻¹ * (d⁻¹ * b⁻¹) = x * b * (d * x⁻¹ * d⁻¹) * b⁻¹ := by group
    _ = x * b * x⁻¹ * b⁻¹ := by rw [h.inv_right.eq, mul_inv_cancel_right]

end CFSG.Walter

namespace CFSG.QuasithinUnique.Fin257
open scoped commutatorElement Pointwise

public theorem exists_conj_sylow {M : Type} [Group M] [Finite M] {S U : Subgroup M} (hS : IsPGroup 2 S)
    (hSi : ¬ 2 ∣ S.index) (hU : IsPGroup 2 U) (hUi : ¬ 2 ∣ U.index) :
    ∃ m : M, ∀ x : M, x ∈ U ↔ m⁻¹ * x * m ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S' : Sylow 2 M := hS.toSylow hSi
  let U' : Sylow 2 M := hU.toSylow hUi
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M S' U'
  refine ⟨g, fun x => ?_⟩
  have hU' : (U : Subgroup M) = MulAut.conj g • (S : Subgroup M) := by
    have h1 : ((g • S' : Sylow 2 M) : Subgroup M) = MulAut.conj g • (S' : Subgroup M) :=
      Sylow.coe_subgroup_smul
    rw [hg] at h1
    exact h1
  rw [hU', Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

end CFSG.QuasithinUnique.Fin257

namespace CFSG

public theorem _root_.CFSG.Quasithin.He9.WrH.eq_one_of_pow_two_three {G : Type*} [Group G] {x : G} {m k : ℕ}
    (h2 : x ^ 2 ^ m = 1) (h3 : x ^ 3 ^ k = 1) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.pow m k (by norm_num)) (orderOf_dvd_of_pow_eq_one h2)
    (orderOf_dvd_of_pow_eq_one h3))

end CFSG

namespace CFSG.EvenSmallLie.OmegaEight.Child8
open Subgroup

public theorem exists_conj_le_sylow {W : Type*} [Group W] [Finite W] {p : ℕ} [Fact p.Prime]
    (P : Sylow p W) {Q : Subgroup W} (hQ : IsPGroup p Q) :
    ∃ w : W, ∀ q ∈ Q, w * q * w⁻¹ ∈ P := by
  obtain ⟨S', hS'⟩ := hQ.exists_le_sylow
  obtain ⟨w, hw⟩ := MulAction.exists_smul_eq W S' P
  refine ⟨w, fun q hq => ?_⟩
  rw [← hw]
  change w * q * w⁻¹ ∈ ((w • S' : Sylow p W) : Subgroup W)
  rw [Sylow.coe_subgroup_smul, mem_smul_pointwise_iff_exists]
  exact ⟨q, hS' hq, by rw [MulAut.smul_def, MulAut.conj_apply]⟩

end CFSG.EvenSmallLie.OmegaEight.Child8

namespace CFSG.Asc75
variable {G : Type*} [Group G]

public theorem exists_conj_le_sylow [Finite G] {p : ℕ} [Fact p.Prime] (K : Subgroup G) (S : Sylow p G)
    (hSK : (S : Subgroup G) ≤ K) (W : Subgroup G) (hWK : W ≤ K) (hW : IsPGroup p W) :
    ∃ c ∈ K, W.map (MulAut.conj c).toMonoidHom ≤ S := by
  let S' : Sylow p K := S.subtype hSK
  have hW' : IsPGroup p (W.subgroupOf K) :=
    hW.of_equiv (Subgroup.subgroupOfEquivOfLe hWK).symm
  obtain ⟨P, hP⟩ := hW'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K P S'
  refine ⟨(g : G), g.property, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwP : (⟨w, hWK hw⟩ : K) ∈ (P : Subgroup K) := hP hw
  have hmem : MulAut.conj g (⟨w, hWK hw⟩ : K) ∈ ((g • P : Sylow p K) : Subgroup K) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hwP
  rw [hg] at hmem
  have hmem' : MulAut.conj g (⟨w, hWK hw⟩ : K) ∈ (S : Subgroup G).subgroupOf K := by
    rw [← Sylow.coe_subtype S hSK]
    exact hmem
  exact hmem'

end CFSG.Asc75

namespace CFSG.LocalAnalysis.SymplecticFourStandard.GomiFusion.Setup
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.exists_conj_le_sylow_of_isPGroup [Finite G] {H : Subgroup G} (R : Sylow 2 H) {X : Subgroup G}
    (hXH : X ≤ H) (hX : IsPGroup 2 X) :
    ∃ c ∈ H, ∀ y ∈ X, c⁻¹ * y * c ∈ (R : Subgroup H).map H.subtype := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨R', hR'⟩ := (hX.of_equiv (subgroupOfEquivOfLe hXH).symm).exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq H R' R
  refine ⟨((c⁻¹ : H) : G), (c⁻¹ : H).2, fun y hy => ?_⟩
  have hmem : MulAut.conj c • (⟨y, hXH hy⟩ : H) ∈ ((c • R' : Sylow 2 H) : Subgroup H) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ (hR' (mem_subgroupOf.mpr hy))
  rw [hc] at hmem
  refine ⟨_, hmem, ?_⟩
  simp [MulAut.smul_def, MulAut.conj_apply]

end CFSG.LocalAnalysis.SymplecticFourStandard.GomiFusion.Setup

namespace CFSG.Quasithin.BlueprintB2
open CFSG
variable {G : Type*} [Group G]

public theorem isElementaryAbelian_bot (p : ℕ) : IsElementaryAbelian p (⊥ : Subgroup G) :=
  RankThree.PartOne.Sec9B.isElementaryAbelian_iff_forall.mpr
    ⟨fun a ha b hb => by rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb],
      fun a ha => by rw [Subgroup.mem_bot.mp ha]; exact one_pow p⟩

end CFSG.Quasithin.BlueprintB2

namespace CFSG.RankThree.S4Free.Stell
open Subgroup
open scoped Pointwise
universe u
variable {H : Type u} [Group H] [Finite H]

public theorem exists_minimal_subgroup (P : Subgroup H → Prop) (hP : ∃ K, P K) :
    ∃ K, P K ∧ ∀ K', P K' → K' ≤ K → K' = K := by
  obtain ⟨K, hK⟩ := exists_minimal_of_wellFoundedLT P hP
  exact ⟨K, hK.1, fun K' hK' hle => le_antisymm hle (hK.2 hK' hle)⟩

end CFSG.RankThree.S4Free.Stell

namespace CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem exists_conj_mem_sylow (S : Sylow 2 X) {a : X} (ha : orderOf a = 2) :
    ∃ x : X, x * a * x⁻¹ ∈ (S : Subgroup X) := by
  have hP : IsPGroup 2 (zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq X Q S
  refine ⟨x, ?_⟩
  have h := Subgroup.smul_mem_pointwise_smul a (MulAut.conj x) (Q : Subgroup X)
    (hQ (Subgroup.mem_zpowers a))
  rw [← Sylow.coe_subgroup_smul, hx] at h
  exact h

end CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine

namespace CFSG.EvenSporadicStandard.M24Std
open Subgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem exists_sylow_ge {A : Subgroup G} (hAL : A ≤ L) (hAp : IsPGroup 2 A) :
    ∃ U : Subgroup G, A ≤ U ∧ U ≤ L ∧ IsPGroup 2 U ∧ ¬ 2 ∣ (U.subgroupOf L).index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAp' : IsPGroup 2 (A.subgroupOf L) := hAp.of_equiv (Subgroup.subgroupOfEquivOfLe hAL).symm
  obtain ⟨Q, hQ⟩ := hAp'.exists_le_sylow
  refine ⟨(Q : Subgroup L).map L.subtype, ?_, Subgroup.map_subtype_le _, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hAL hx⟩, hQ hx, rfl⟩
  · exact Q.isPGroup.of_equiv (Subgroup.equivMapOfInjective _ L.subtype L.subtype_injective)
  · have : ((Q : Subgroup L).map L.subtype).subgroupOf L = Q := by
      rw [Subgroup.subgroupOf]
      exact Subgroup.comap_map_eq_self_of_injective L.subtype_injective _
    rw [this]
    exact Sylow.not_dvd_index Q

end CFSG.EvenSporadicStandard.M24Std

namespace CFSG.QuasiDihedralFusion
universe u v
variable {A : Type u} {B : Type v} [Group A] [Group B] [Finite A] (φ : A →* B)

public theorem exists_sylow_map_eq (hφ : Function.Surjective φ) (S' : Sylow 2 B) :
    ∃ S : Sylow 2 A, (S : Subgroup A).map φ = S' := by
  have : Finite B := Finite.of_surjective φ hφ
  obtain ⟨S⟩ : Nonempty (Sylow 2 A) := inferInstance
  let T : Sylow 2 B := S.mapSurjective hφ
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq B T S'
  obtain ⟨g, rfl⟩ := hφ b
  refine ⟨g • S, ?_⟩
  rw [← hb, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul, Sylow.coe_mapSurjective]
  ext x
  rw [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact ⟨φ c, ⟨c, hc, rfl⟩, by simp [MulAut.smul_def]⟩
  · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨MulAut.conj g • c, (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c, hc, rfl⟩, ?_⟩
    simp [MulAut.smul_def]

end CFSG.QuasiDihedralFusion

namespace CFSG.GroupTheory.WielandtProduct

public theorem eq_top_of_forall_sylow_le {X : Type*} [Group X] [Finite X] {K : Subgroup X}
    (h : ∀ p : ℕ, p.Prime → ∃ P : Sylow p X, (P : Subgroup X) ≤ K) : K = ⊤ := by
  apply Subgroup.index_eq_one.mp
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hdvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hP⟩ := h q hq
  exact P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le hP))

end CFSG.GroupTheory.WielandtProduct
