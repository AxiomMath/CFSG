module

public import Mathlib.GroupTheory.Complement
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.OrderOfElement

public noncomputable section

namespace CFSG.GroupTheory

open scoped Pointwise

namespace ComplementLifting

variable {G : Type*} [Group G] {N H K : Subgroup G} [N.Normal] [IsMulCommutative N]

omit [IsMulCommutative N] in
theorem existsUnique_part (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) {h : G} (hh : h ∈ H) :
    ∃! n : N, (n : G)⁻¹ * h ∈ K := by
  have hmem : h ∈ ((N ⊔ K : Subgroup G) : Set G) := by rw [hsup]; exact hh
  rw [Subgroup.normal_mul] at hmem
  obtain ⟨n, hn, k, hk, rfl⟩ := Set.mem_mul.mp hmem
  refine ⟨⟨n, hn⟩, by simpa only [inv_mul_cancel_left, SetLike.mem_coe] using hk, ?_⟩
  intro m hm
  have hmk : (m : G)⁻¹ * n ∈ K := by
    have h := K.mul_mem hm (K.inv_mem hk)
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using h
  have hmN : (m : G)⁻¹ * n ∈ N := N.mul_mem (N.inv_mem m.property) hn
  have hone : (m : G)⁻¹ * n = 1 := by
    have h : (m : G)⁻¹ * n ∈ N ⊓ K := ⟨hmN, hmk⟩
    rwa [hNK, Subgroup.mem_bot] at h
  exact Subtype.ext (inv_mul_eq_one.mp hone)

open Classical in
def part (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) (g : G) : N :=
  if hg : g ∈ H then (existsUnique_part hNK hsup hg).exists.choose else 1

omit [IsMulCommutative N] in
theorem part_spec (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) {h : G} (hh : h ∈ H) :
    ((part hNK hsup h : N) : G)⁻¹ * h ∈ K := by
  simp only [part, hh, ↓reduceDIte]
  exact (existsUnique_part hNK hsup hh).exists.choose_spec

omit [IsMulCommutative N] in
theorem part_eq (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) {h : G} (hh : h ∈ H) {n : N}
    (hn : (n : G)⁻¹ * h ∈ K) : part hNK hsup h = n :=
  (existsUnique_part hNK hsup hh).unique (part_spec hNK hsup hh) hn

omit [IsMulCommutative N] in
theorem part_of_mem (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) (n : N) :
    part hNK hsup (n : G) = n := by
  have hnH : (n : G) ∈ H := hsup ▸ Subgroup.mem_sup_left n.property
  exact part_eq hNK hsup hnH (by rw [inv_mul_cancel]; exact K.one_mem)

theorem conjNormal_of_mem (n m : N) : MulAut.conjNormal (n : G) m = m := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply]
  have h : n * m = m * n := (IsMulCommutative.is_comm (M := N)).comm n m
  have h' : (n : G) * m = m * n := congrArg Subtype.val h
  rw [h', mul_inv_cancel_right]

theorem part_mul (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) {h h₁ : G} (hh : h ∈ H)
    (hh₁ : h₁ ∈ H) :
    part hNK hsup (h * h₁) = part hNK hsup h * MulAut.conjNormal h (part hNK hsup h₁) := by
  apply part_eq hNK hsup (H.mul_mem hh hh₁)
  set n := part hNK hsup h
  set c := MulAut.conjNormal h (part hNK hsup h₁)
  have hc : (c : G) = h * (part hNK hsup h₁ : G) * h⁻¹ := MulAut.conjNormal_apply _ _
  have hcomm : n * c = c * n := (IsMulCommutative.is_comm (M := N)).comm n c
  have hinv : ((n * c : N) : G)⁻¹ = (n : G)⁻¹ * (c : G)⁻¹ := by
    rw [hcomm, Subgroup.coe_mul, mul_inv_rev]
  rw [hinv, hc]
  have heq : (n : G)⁻¹ * (h * (part hNK hsup h₁ : G) * h⁻¹)⁻¹ * (h * h₁) =
      ((n : G)⁻¹ * h) * (((part hNK hsup h₁ : N) : G)⁻¹ * h₁) := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [heq]
  exact K.mul_mem (part_spec hNK hsup hh) (part_spec hNK hsup hh₁)

theorem out_inv_mul_mem (g : G) (x : G ⧸ H) : (g • x).out⁻¹ * g * x.out ∈ H := by
  have h : ((g • x).out : G ⧸ H) = ((g * x.out : G) : G ⧸ H) := by
    rw [QuotientGroup.out_eq']
    conv_rhs => rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h

abbrev commGroupOf (N : Subgroup G) [IsMulCommutative N] : CommGroup N :=
  .mk (IsMulCommutative.is_comm (M := N)).comm

attribute [local instance] commGroupOf

variable [Fintype (G ⧸ H)]

def transferPart (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) (g : G) : N :=
  ∏ x : G ⧸ H, MulAut.conjNormal (g • x).out (part hNK hsup ((g • x).out⁻¹ * g * x.out))

theorem transferPart_mul (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) (g g₁ : G) :
    transferPart hNK hsup (g * g₁) =
      transferPart hNK hsup g * MulAut.conjNormal g (transferPart hNK hsup g₁) := by
  have hterm : ∀ x : G ⧸ H,
      MulAut.conjNormal ((g * g₁) • x).out
          (part hNK hsup (((g * g₁) • x).out⁻¹ * (g * g₁) * x.out)) =
        MulAut.conjNormal (g • (g₁ • x)).out
            (part hNK hsup ((g • (g₁ • x)).out⁻¹ * g * (g₁ • x).out)) *
          MulAut.conjNormal g (MulAut.conjNormal (g₁ • x).out
            (part hNK hsup ((g₁ • x).out⁻¹ * g₁ * x.out))) := by
    intro x
    rw [mul_smul]
    set y := g₁ • x
    have hsplit : (g • y).out⁻¹ * (g * g₁) * x.out =
        ((g • y).out⁻¹ * g * y.out) * (y.out⁻¹ * g₁ * x.out) := by group
    rw [hsplit, part_mul hNK hsup (out_inv_mul_mem g y) (out_inv_mul_mem g₁ x), map_mul]
    congr 1
    have hcancel : (g • y).out * ((g • y).out⁻¹ * g * y.out) = g * y.out := by group
    rw [← MulAut.mul_apply, ← map_mul, hcancel, map_mul, MulAut.mul_apply]
  unfold transferPart
  rw [Finset.prod_congr rfl (fun x _ => hterm x), Finset.prod_mul_distrib, map_prod]
  congr 1
  exact Equiv.prod_comp (MulAction.toPerm g₁) (fun y : G ⧸ H => MulAut.conjNormal (g • y).out
    (part hNK hsup ((g • y).out⁻¹ * g * y.out)))

theorem transferPart_of_mem (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) (n : N) :
    transferPart hNK hsup (n : G) = n ^ Fintype.card (G ⧸ H) := by
  have hNH : N ≤ H := hsup ▸ le_sup_left
  have hterm : ∀ x : G ⧸ H, MulAut.conjNormal ((n : G) • x).out
      (part hNK hsup (((n : G) • x).out⁻¹ * n * x.out)) = n := by
    intro x
    have hfix : (n : G) • x = x := by
      rw [← QuotientGroup.out_eq' x, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      apply hNH
      have h := ‹N.Normal›.conj_mem _ (N.inv_mem n.property) (x.out)⁻¹
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using h
    rw [hfix]
    have hmem : (x.out)⁻¹ * n * x.out ∈ N := by
      simpa only [inv_inv] using ‹N.Normal›.conj_mem _ n.property (x.out)⁻¹
    rw [part_of_mem hNK hsup ⟨_, hmem⟩]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    group
  unfold transferPart
  rw [Finset.prod_congr rfl (fun x _ => hterm x), Finset.prod_const, Finset.card_univ]

end ComplementLifting

open ComplementLifting in
theorem abelian_normal_coprime_index_complement_lifting {G : Type*} [Group G] [Finite G]
    (N H K : Subgroup G) [N.Normal] [IsMulCommutative N] (hcop : Nat.Coprime H.index (Nat.card N))
    (hNK : N ⊓ K = ⊥) (hsup : N ⊔ K = H) :
    ∃ D : Subgroup G, Subgroup.IsComplement' N D ∧ N ⊓ D = ⊥ ∧ N ⊔ D = ⊤ := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ : CommGroup N := commGroupOf N
  have hm : Fintype.card (G ⧸ H) = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_of_coprime 1 (hm ▸ hcop) Nat.card_pos.ne'
  have hroot : ∀ n : N, (n ^ Fintype.card (G ⧸ H)) ^ r = n := by
    intro n
    rw [← pow_mul, ← pow_mod_natCard, hr, pow_mod_natCard, pow_one]
  let c : G → N := fun g => transferPart hNK hsup g ^ r
  have hc_mul : ∀ g g₁ : G, c (g * g₁) = c g * MulAut.conjNormal g (c g₁) := by
    intro g g₁
    simp only [c, transferPart_mul, mul_pow, map_pow]
  have hc_mem : ∀ n : N, c n = n := fun n => by simp only [c, transferPart_of_mem, hroot]
  have hc_one : c 1 = 1 := by
    have h := hc_mul 1 1
    rw [mul_one, map_one, MulAut.one_apply] at h
    exact left_eq_mul.mp h
  let D : Subgroup G :=
    { carrier := {g | c g = 1}
      one_mem' := hc_one
      mul_mem' := by
        intro a b ha hb
        change c (a * b) = 1
        rw [hc_mul, show c a = 1 from ha, show c b = 1 from hb, map_one, mul_one]
      inv_mem' := by
        intro a ha
        change c a⁻¹ = 1
        have h := hc_mul a⁻¹ a
        rw [inv_mul_cancel, hc_one, show c a = 1 from ha, map_one, mul_one] at h
        exact h.symm }
  have hdisj : N ⊓ D = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have h1 : c g = 1 := hg.2
    rw [show g = ((⟨g, hg.1⟩ : N) : G) from rfl, hc_mem] at h1
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
  have hmul : (N : Set G) * (D : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => Set.mem_mul.mpr
      ⟨(c g : G), (c g).property, (c g : G)⁻¹ * g, ?_, by group⟩
    change c ((c g : G)⁻¹ * g) = 1
    rw [hc_mul, ← Subgroup.coe_inv, hc_mem, conjNormal_of_mem, inv_mul_cancel]
  have hcompl : Subgroup.IsComplement' N D :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hdisj) hmul
  exact ⟨D, hcompl, hdisj, hcompl.sup_eq_top⟩

end CFSG.GroupTheory

end

namespace CFSG

open scoped commutatorElement Pointwise in
public theorem commutator_sup_le_left {H : Type*} [Group H] {A B Q : Subgroup H}
    (hAB : A ≤ Subgroup.normalizer (B : Set H)) (hBQ : B ≤ Subgroup.centralizer (Q : Set H)) :
    ⁅A ⊔ B, Q⁆ ≤ ⁅A, Q⁆ := by
  rw [Subgroup.commutator_le]
  intro y hy q hq
  have hy' : y ∈ ((A ⊔ B : Subgroup H) : Set H) := hy
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B hAB] at hy'
  obtain ⟨u, hu, v, hv, huv⟩ := hy'
  have huv' : u * v = y := huv
  rw [← huv', commutatorElement_mul_left_eq_conj_mul]
  have hvq : ⁅v, q⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.mp (hBQ hv) q hq).symm
  rw [hvq, mul_one, mul_inv_cancel, one_mul]
  exact Subgroup.commutator_mem_commutator hu hq

end CFSG

namespace CFSG.LocalAnalysis.EvenBN.Common
open Subgroup
open scoped Pointwise commutatorElement
variable {Q : Type*} [Group Q]

public theorem _root_.CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN2Aux.map_inf_centralizer_aux (e : MulAut Q) (X H : Subgroup Q) :
    (X ⊓ centralizer (H : Set Q)).map e.toMonoidHom =
      X.map e.toMonoidHom ⊓ centralizer ((H.map e.toMonoidHom : Subgroup Q) : Set Q) := by
  ext y
  rw [mem_map_equiv, mem_inf, mem_inf, mem_map_equiv, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · rintro ⟨hX, hC⟩
    refine ⟨hX, fun h hh => ?_⟩
    rw [SetLike.mem_coe, mem_map_equiv] at hh
    have := congrArg e (hC _ hh)
    simpa using this
  · rintro ⟨hX, hC⟩
    refine ⟨hX, fun h hh => ?_⟩
    have hh' : e h ∈ ((H.map e.toMonoidHom : Subgroup Q) : Set Q) := by
      rw [SetLike.mem_coe, mem_map_equiv]
      simpa using hh
    have := congrArg e.symm (hC _ hh')
    simpa using this

end CFSG.LocalAnalysis.EvenBN.Common

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.tcpr_unique {D₀ D₁ : Subgroup G} (hinf : D₀ ⊓ D₁ = ⊥)
    {p q r s : G} (hp : p ∈ D₀) (hq : q ∈ D₁) (hr : r ∈ D₀) (hs : s ∈ D₁)
    (h : p * q = r * s) : p = r ∧ q = s := by
  have h1 : p⁻¹ * r = q * s⁻¹ := by
    calc p⁻¹ * r = p⁻¹ * (r * s) * s⁻¹ := by group
      _ = p⁻¹ * (p * q) * s⁻¹ := by rw [← h]
      _ = q * s⁻¹ := by group
  have h2 : p⁻¹ * r ∈ D₀ ⊓ D₁ :=
    ⟨D₀.mul_mem (D₀.inv_mem hp) hr, h1 ▸ D₁.mul_mem hq (D₁.inv_mem hs)⟩
  rw [hinf, Subgroup.mem_bot] at h2
  have hpr : p = r := by rwa [inv_mul_eq_one] at h2
  refine ⟨hpr, ?_⟩
  rw [hpr] at h
  exact mul_left_cancel h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1QuotAux
open Subgroup
open CFSG.LocalAnalysis.EvenBN.Common
open Subgroup
open CFSG.LocalAnalysis.EvenBN.Common

public theorem mem_zpowers_sq_of_odd {Γ : Type} [Group Γ] {j : Γ} (hodd : Odd (orderOf j)) :
    j ∈ zpowers (j ^ 2) := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨(k + 1 : ℕ), ?_⟩
  simp only [zpow_natCast]
  have h1 : (j ^ 2) ^ (k + 1) = j ^ (2 * k + 2) := by rw [← pow_mul]; congr 1
  have h2 : j ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one j
  rw [h1, show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ, h2, one_mul]

end CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1QuotAux

namespace CFSG.Quasithin.Stroth
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_subgroupOf_eq {L T : Subgroup G} (hTL : T ≤ L) :
    Subgroup.normalizer ((T.subgroupOf L : Subgroup ↥L) : Set ↥L) =
      (L ⊓ Subgroup.normalizer (T : Set G)).subgroupOf L := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_normalizer_iff,
    Subgroup.mem_normalizer_iff]
  constructor
  · intro hx
    refine ⟨x.2, ?_⟩
    intro t
    constructor
    · intro ht
      have h1 : (⟨t, hTL ht⟩ : ↥L) ∈ T.subgroupOf L := Subgroup.mem_subgroupOf.mpr ht
      exact Subgroup.mem_subgroupOf.mp ((hx ⟨t, hTL ht⟩).mp h1)
    · intro ht
      have htL : t ∈ L := by
        have h1 : x * t * x⁻¹ ∈ L := hTL ht
        have h2 : x⁻¹ * (x * t * x⁻¹) * x ∈ L :=
          L.mul_mem (L.mul_mem (L.inv_mem x.2) h1) x.2
        have h2' : x⁻¹ * (x * t * x⁻¹) * x = t := by
          change (x : G)⁻¹ * ((x : G) * t * (x : G)⁻¹) * (x : G) = t
          group
        rwa [h2'] at h2
      have h1 : (⟨t, htL⟩ : ↥L) ∈ T.subgroupOf L := by
        refine (hx ⟨t, htL⟩).mpr ?_
        exact Subgroup.mem_subgroupOf.mpr ht
      exact Subgroup.mem_subgroupOf.mp h1
  · rintro ⟨-, hxN⟩ t
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact hxN t

end CFSG.Quasithin.Stroth

namespace CFSG.Quasithin.F7Two

public theorem mul_self_eq_one_of_card_le_two {Γ : Type*} [Group Γ] [Finite Γ] {B : Subgroup Γ}
    (hB : Nat.card B ≤ 2) {a : Γ} (ha : a ∈ B) : a * a = 1 := by
  by_cases h1 : a = 1
  · simp [h1]
  · have hnt : Nontrivial ↥B := ⟨⟨⟨a, ha⟩, 1, fun h => h1 (congrArg Subtype.val h)⟩⟩
    have h2 : 2 ≤ Nat.card ↥B := Finite.one_lt_card_iff_nontrivial.mpr hnt
    have h3 : Nat.card ↥B = 2 := le_antisymm hB h2
    have h4 : (⟨a, ha⟩ : ↥B) ^ Nat.card ↥B = 1 := pow_card_eq_one'
    rw [h3, pow_two] at h4
    exact congrArg Subtype.val h4

end CFSG.Quasithin.F7Two

namespace CFSG.Quasithin.Background.Harris.KFact2d
open CFSG.Quasithin
variable {X : Type} [Group X]

public lemma conj_mem_centralizer {t : X} {A : Subgroup X}
    (hA : t ∈ Subgroup.normalizer (A : Set X)) {h : X}
    (hh : h ∈ Subgroup.centralizer (A : Set X)) :
    t * h * t⁻¹ ∈ Subgroup.centralizer (A : Set X) := by
  rw [Subgroup.mem_centralizer_iff] at hh ⊢
  intro g hg
  have hg' : t⁻¹ * g * t ∈ A := by
    have := (Subgroup.mem_normalizer_iff.mp hA (t⁻¹ * g * t)).mpr
    apply this
    simpa [mul_assoc] using hg
  have := hh _ hg'
  calc g * (t * h * t⁻¹) = t * ((t⁻¹ * g * t) * h) * t⁻¹ := by group
    _ = t * (h * (t⁻¹ * g * t)) * t⁻¹ := by rw [this]
    _ = t * h * t⁻¹ * g := by group

end CFSG.Quasithin.Background.Harris.KFact2d

namespace CFSG.ComponentClassification.AS81.Sec2

public theorem eq_one_of_pow_three_of_pow_two_pow {M : Type*} [Monoid M] {x : M} {m : ℕ}
    (h3 : x ^ 3 = 1) (h2 : x ^ 2 ^ m = 1) : x = 1 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3) with h | h
  · exact orderOf_eq_one_iff.mp h
  · have h2' := orderOf_dvd_of_pow_eq_one h2
    rw [h] at h2'
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2') (by norm_num)

end CFSG.ComponentClassification.AS81.Sec2

namespace CFSG.Quasithin.He12
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_inf_centralizer {Mc V : Subgroup G}
    (hn : Mc ≤ Subgroup.normalizer (V : Set G)) {g d : G} (hg : g ∈ Mc)
    (hd : d ∈ Mc ⊓ Subgroup.centralizer (V : Set G)) :
    g * d * g⁻¹ ∈ Mc ⊓ Subgroup.centralizer (V : Set G) := by
  refine ⟨Mc.mul_mem (Mc.mul_mem hg hd.1) (Mc.inv_mem hg), Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro v hv
  have h1 : g⁻¹ * v * g ∈ V := by
    have := (Subgroup.mem_normalizer_iff.mp (hn (Mc.inv_mem hg)) v).mp hv
    simpa using this
  have h2 := Subgroup.mem_centralizer_iff.mp hd.2 _ h1
  calc v * (g * d * g⁻¹) = g * ((g⁻¹ * v * g) * d) * g⁻¹ := by group
    _ = g * (d * (g⁻¹ * v * g)) * g⁻¹ := by rw [h2]
    _ = g * d * g⁻¹ * v := by group

end CFSG.Quasithin.He12

namespace CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftSC

public theorem dihedral_conj {G : Type*} [Group G] {t d : G} (ht : t * t = 1) (hd : d * d = 1)
    {n : ℕ} (hn : Odd n) (hr : (t * d) ^ n = 1) :
    ∃ j : ℕ, d = ((t * d) ^ j)⁻¹ * t * (t * d) ^ j := by
  obtain ⟨m, rfl⟩ := hn
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hdinv : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  have h1 : t * (t * d) * t⁻¹ = (t * d)⁻¹ := by
    rw [htinv, mul_inv_rev, hdinv, htinv, ← mul_assoc, ht, one_mul]
  have h2 : ∀ k : ℕ, t * (t * d) ^ k * t⁻¹ = ((t * d) ^ k)⁻¹ := by
    intro k
    rw [← conj_pow, h1, inv_pow]
  refine ⟨m + 1, ?_⟩
  have h3 : ((t * d) ^ (m + 1))⁻¹ * t = t * (t * d) ^ (m + 1) := by
    rw [← h2]; group
  rw [h3, mul_assoc, ← pow_add]
  have : m + 1 + (m + 1) = (2 * m + 1) + 1 := by ring
  rw [this, pow_succ, hr, one_mul, ← mul_assoc, ht, one_mul]

end CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftSC

namespace CFSG.Quasithin.S1421QA17
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mul_self {y : G} (hy2 : y * y = 1) (g : G) :
    (g * y * g⁻¹) * (g * y * g⁻¹) = 1 := by
  calc (g * y * g⁻¹) * (g * y * g⁻¹) = g * (y * y) * g⁻¹ := by group
    _ = 1 := by rw [hy2]; group

end CFSG.Quasithin.S1421QA17

namespace CFSG.Quasithin.SmithD321
variable {Ω : Type} [Group Ω]

public theorem commute_of_inf_eq_bot {M N : Subgroup Ω}
    (hMN : ∀ n ∈ N, ∀ m ∈ M, n * m * n⁻¹ ∈ M) (hNM : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hinf : M ⊓ N = ⊥) {m n : Ω} (hm : m ∈ M) (hn : n ∈ N) : m * n = n * m := by
  have h1 : m * n * m⁻¹ * n⁻¹ ∈ M := by
    have := M.mul_mem hm (hMN n hn m⁻¹ (M.inv_mem hm))
    simpa [mul_assoc] using this
  have h2 : m * n * m⁻¹ * n⁻¹ ∈ N := N.mul_mem (hNM m hm n hn) (N.inv_mem hn)
  have h3 : m * n * m⁻¹ * n⁻¹ = 1 := by
    have h4 : m * n * m⁻¹ * n⁻¹ ∈ M ⊓ N := ⟨h1, h2⟩
    rw [hinf] at h4
    exact h4
  calc m * n = m * n * m⁻¹ * n⁻¹ * (n * m) := by group
    _ = n * m := by rw [h3, one_mul]

end CFSG.Quasithin.SmithD321

namespace CFSG.LocalAnalysis.EvenBN.Common
open Subgroup
open scoped Pointwise commutatorElement

public theorem card_map_mul_card_inf_ker {A B : Type*} [Group A] [Group B] [Finite A] (f : A →* B)
    (H : Subgroup A) : Nat.card (H.map f) * Nat.card (H ⊓ f.ker : Subgroup A) = Nat.card H := by
  set g : H →* B := f.comp H.subtype with hg
  have hrange : g.range = H.map f := by
    rw [hg, MonoidHom.range_comp, range_subtype]
  have hker : g.ker = f.ker.subgroupOf H := by
    rw [hg, ← MonoidHom.comap_ker]
    rfl
  have h1 : Nat.card g.range = Nat.card (H ⧸ g.ker) :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv).symm
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
  have h3 : Nat.card g.ker = Nat.card (H ⊓ f.ker : Subgroup A) := by
    rw [hker]
    have : Nat.card ((f.ker.subgroupOf H).map H.subtype) = Nat.card (f.ker.subgroupOf H) :=
      Subgroup.card_map_of_injective H.subtype_injective
    rw [Subgroup.subgroupOf_map_subtype, inf_comm] at this
    exact this.symm
  rw [← hrange, h1, ← h3, ← h2]

end CFSG.LocalAnalysis.EvenBN.Common

namespace CFSG.Quasithin.B2F
universe u
variable {G : Type u} [Group G]

public theorem normal_closure_odd : (Subgroup.closure {x : G | Odd (orderOf x)}).Normal := by
  refine ⟨fun n hn g => ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    apply Subgroup.subset_closure
    show Odd (orderOf (g * x * g⁻¹))
    have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    rw [show g * x * g⁻¹ = (MulAut.conj g).toMonoidHom x from rfl, this]
    exact hx
  | one => simp
  | mul x y hx hy ihx ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihx ihy
  | inv x hx ih => simpa [mul_assoc] using Subgroup.inv_mem _ ih

end CFSG.Quasithin.B2F
