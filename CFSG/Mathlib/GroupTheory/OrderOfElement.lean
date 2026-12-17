module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Computability.Reduce
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Transfer
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Topology.Closure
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
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
public import Lean.Elab.Tactic.Omega.MinNatAbs
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Perm.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.IndexNormal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.OrderOfElement`

Lemmas about notions from `Mathlib.GroupTheory.OrderOfElement` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

theorem a2_orderOf_conj_eq_two {G : Type*} [Group G] {c : G} (hc : orderOf c = 2) (g : G) :
    orderOf (g * c * g⁻¹) = 2 := by
  rw [← hc]
  have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c
  simpa [MulAut.conj_apply] using this

theorem braid_of_orderOf_eq_three {G : Type*} [Group G] {d e : G} (hd : d * d = 1)
    (he : e * e = 1) (h3 : orderOf (d * e) = 3) : d * e * d = e * d * e := by
  have hd' : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  have he' : e⁻¹ = e := inv_eq_of_mul_eq_one_right he
  have hc : (d * e) ^ 3 = 1 := by
    rw [← h3]
    exact pow_orderOf_eq_one _
  have h : d * e * d * (e * d * e) = 1 := by
    rw [← hc, pow_three]
    group
  calc d * e * d = (e * d * e)⁻¹ := eq_inv_of_mul_eq_one_left h
    _ = e⁻¹ * d⁻¹ * e⁻¹ := by group
    _ = e * d * e := by rw [hd', he']

theorem burnsideF4h_tits_of_orderOf_two {X : Type} [Group X] {x : X} (h : orderOf x = 2) :
    x ≠ 1 ∧ x * x = 1 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [orderOf_one] at h
    omega
  · rw [← sq, ← h, pow_orderOf_eq_one]

theorem burnsideF4n_orderOf_mul_comm {G : Type*} [Group G] (a b : G) :
    orderOf (a * b) = orderOf (b * a) :=
  SemiconjBy.orderOf_eq b (by simp [SemiconjBy, mul_assoc])

theorem card_closure_pair_sq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {a b : G}
    (hab : Commute a b) (ha : orderOf a = p) (hb : orderOf b = p)
    (hind : b ∉ Subgroup.zpowers a) : Nat.card ↥(Subgroup.closure ({a, b} : Set G)) = p ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hcomm : ∀ x ∈ Subgroup.zpowers a, ∀ y ∈ Subgroup.zpowers b, Commute x y := by
    intro x hx y hy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact hab.zpow_zpow m n
  have hcb : Nat.card ↥(Subgroup.zpowers b) = p := by rw [Nat.card_zpowers, hb]
  have hca : Nat.card ↥(Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha]
  have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
    have : Fact (Nat.card ↥(Subgroup.zpowers b)).Prime := ⟨by rw [hcb]; exact hp⟩
    have h := Subgroup.eq_bot_or_eq_top_of_prime_card
      ((Subgroup.zpowers a ⊓ Subgroup.zpowers b).subgroupOf (Subgroup.zpowers b))
    rcases h with h | h
    · rw [Subgroup.subgroupOf_eq_bot] at h
      have h' := disjoint_iff.1 h
      rwa [inf_assoc, inf_idem] at h'
    · exfalso
      apply hind
      have hbb : (⟨b, Subgroup.mem_zpowers b⟩ : ↥(Subgroup.zpowers b)) ∈
          (Subgroup.zpowers a ⊓ Subgroup.zpowers b).subgroupOf (Subgroup.zpowers b) := by
        rw [h]; exact Subgroup.mem_top _
      exact (Subgroup.mem_subgroupOf.1 hbb).1
  let φ : Subgroup.zpowers a × Subgroup.zpowers b →* G :=
    MonoidHom.noncommCoprod (Subgroup.zpowers a).subtype (Subgroup.zpowers b).subtype
      fun x y => hcomm x x.2 y y.2
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, y⟩ hxy
    have hxy' : (x : G) * y = 1 := hxy
    have hx : (x : G) = (y : G)⁻¹ := eq_inv_of_mul_eq_one_left hxy'
    have hmem : (x : G) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
      ⟨x.2, by rw [hx]; exact (Subgroup.zpowers b).inv_mem y.2⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hy : (y : G) = 1 := inv_eq_one.1 (hx.symm.trans hmem)
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext hy)
  have hrange : φ.range = Subgroup.closure ({a, b} : Set G) := by
    have h1 : φ.range = (Subgroup.zpowers a).subtype.range ⊔ (Subgroup.zpowers b).subtype.range :=
      MonoidHom.noncommCoprod_range _ _ _
    rw [h1, Subgroup.range_subtype, Subgroup.range_subtype, Set.insert_eq,
      Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]
  rw [← hrange, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_prod, hca, hcb,
    sq]

theorem card_le_sq_of_exponent {p e : ℕ} (hp : p.Prime)
    (H : Subgroup (Fin 2 → Multiplicative (ZMod (p ^ e)))) (hH : ∀ h ∈ H, h ^ p = 1) :
    Nat.card H ≤ p ^ 2 := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let _ : Fintype (Multiplicative (ZMod (p ^ e))) := Fintype.ofFinite _
  have hcyc : Nat.card {a : Multiplicative (ZMod (p ^ e)) // a ^ p = 1} ≤ p := by
    have := IsCyclic.card_pow_eq_one_le (α := Multiplicative (ZMod (p ^ e))) hp.pos
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact this
  let ι : H → (Fin 2 → {a : Multiplicative (ZMod (p ^ e)) // a ^ p = 1}) := fun h i =>
    ⟨(h : Fin 2 → Multiplicative (ZMod (p ^ e))) i, by simpa using congrFun (hH h h.2) i⟩
  have hι : Function.Injective ι := fun x y hxy =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hxy i))
  calc Nat.card H ≤ Nat.card (Fin 2 → {a : Multiplicative (ZMod (p ^ e)) // a ^ p = 1}) :=
        Nat.card_le_card_of_injective ι hι
    _ = (Nat.card {a : Multiplicative (ZMod (p ^ e)) // a ^ p = 1}) ^ 2 := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hcyc 2

theorem card_modEq_card_fix {X : Type*} [Finite X] {p : ℕ} [Fact p.Prime]
    (e : Equiv.Perm X) (he : e ^ p = 1) :
    Nat.card X ≡ Nat.card {x : X // e x = x} [MOD p] := by
  have hP : IsPGroup p (Subgroup.zpowers e) := by
    intro x
    refine ⟨1, ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
    apply Subtype.ext
    rw [pow_one, Subgroup.coe_pow, ← hk, ← zpow_natCast, ← _root_.zpow_mul, mul_comm,
      _root_.zpow_mul, zpow_natCast, he, _root_.one_zpow]
    rfl
  have h1 := hP.card_modEq_card_fixedPoints X
  have h2 : Nat.card (MulAction.fixedPoints (Subgroup.zpowers e) X) =
      Nat.card {x : X // e x = x} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    constructor
    · intro hh
      exact hh ⟨e, Subgroup.mem_zpowers e⟩
    · intro hh β
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp β.2
      have : ∀ n : ℤ, (e ^ n) h = h := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ i ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, hh, ih]
        | pred i ih =>
          rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply]
          have : (e⁻¹) h = h := by
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
            exact hh.symm
          rw [this, ih]
      show (β : Equiv.Perm X) h = h
      rw [← hk, this]
  rwa [h2] at h1

theorem card_modEq_card_fixedPoints_iterate {X : Type*} [Finite X] (g : X → X) {r m : ℕ}
    [Fact r.Prime] (hg : ∀ x, g^[r ^ m] x = x) :
    Nat.card X ≡ Nat.card {x // g x = x} [MOD r] := by
  classical
  have := Fintype.ofFinite X
  let g' : Function.End X := g
  have hpow : ∀ (n : ℕ) (x : X), (g' ^ n) x = g^[n] x := by
    intro n
    induction n with
    | zero => intro x; rw [pow_zero]; rfl
    | succ n ih =>
      intro x
      rw [pow_succ]
      show (g' ^ n) (g x) = _
      rw [ih, Function.iterate_succ_apply]
  have hg' : g' ^ r ^ m = 1 := by
    funext x
    rw [hpow]
    exact hg x
  have h1 := Equiv.Perm.card_fixedPoints_modEq hg'
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at h1
  exact h1

theorem card_multiplicative_fin_zmod (p n : ℕ) [Fact p.Prime] :
    Nat.card (Multiplicative (Fin n → ZMod p)) = p ^ n := by
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_multiplicative, ZMod.card]

theorem card_torsion_zmod {p a : ℕ} [Fact p.Prime] (ha : 1 ≤ a) :
    Nat.card {z : Multiplicative (ZMod (p ^ a)) // z ^ p = 1} = p := by
  classical
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hpa : Nat.card (Multiplicative (ZMod (p ^ a))) = p ^ a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hle : Nat.card {z : Multiplicative (ZMod (p ^ a)) // z ^ p = 1} ≤ p := by
    have h := IsCyclic.card_pow_eq_one_le (α := Multiplicative (ZMod (p ^ a))) (n := p) hp.pos
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (by rw [hpa]; exact dvd_pow_self p (by omega))
  have hgp : g ^ p = 1 := by
    have h1 := pow_orderOf_eq_one g
    rw [hg] at h1
    exact h1
  have hge : p ≤ Nat.card {z : Multiplicative (ZMod (p ^ a)) // z ^ p = 1} := by
    have hinj : Function.Injective
        (fun i : Fin p => (⟨g ^ (i : ℕ), by rw [← pow_mul, mul_comm, pow_mul, hgp, one_pow]⟩ :
          {z : Multiplicative (ZMod (p ^ a)) // z ^ p = 1})) := by
      intro i j hij
      have h1 : g ^ (i : ℕ) = g ^ (j : ℕ) := congrArg Subtype.val hij
      have := pow_injOn_Iio_orderOf (x := g) (by rw [hg]; exact i.2) (by rw [hg]; exact j.2) h1
      exact Fin.ext this
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this
  omega

theorem card_zpowers_three {Γ : Type} [Group Γ] {x : Γ} (hx : orderOf x = 3) :
    Nat.card ↥(Subgroup.zpowers x) = 3 := by
  rw [Nat.card_zpowers, hx]

open IsMulCommutative in
theorem central_eq_one_of_abelian_index {E : Type*} [Group E] [Finite E]
    (hE : commutator E = ⊤) {P : Subgroup E} [IsMulCommutative P] {z : E}
    (hzc : z ∈ Subgroup.center E) (hcop : Nat.Coprime (orderOf z) P.index) : z = 1 := by
  set T : E →* P := (MonoidHom.id P).transfer with hT
  have hT1 : ∀ g, T g = 1 := fun g => by
    have h1 : g ∈ commutator E := hE ▸ Subgroup.mem_top g
    exact Group.Abelianization.commutator_le_ker T h1
  have hkey : ∀ (k : ℕ) (g₀ : E), g₀⁻¹ * z ^ k * g₀ ∈ P → g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have hzk : z ^ k ∈ Subgroup.center E := pow_mem hzc k
    rw [mul_assoc, ← (Subgroup.mem_center_iff.mp hzk g₀), inv_mul_cancel_left]
  have h1 := MonoidHom.transfer_eq_pow (MonoidHom.id P) z hkey
  rw [hT1] at h1
  have h2 : z ^ P.index = 1 := by
    have := congrArg Subtype.val h1
    simpa using this.symm
  have h3 := Nat.Coprime.eq_one_of_dvd hcop (orderOf_dvd_of_pow_eq_one h2)
  exact orderOf_eq_one_iff.mp h3

theorem commute_of_mem_normalizer_zpowers {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) {c x : G} (hc : orderOf c = p) (hx : x ^ p = 1)
    (hn : x ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G)) : x * c = c * x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, x * c * x⁻¹ = c ^ j := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
      ((Subgroup.mem_normalizer_iff.mp hn c).mp (Subgroup.mem_zpowers c))
    exact ⟨j, hj.symm⟩
  have hit : ∀ n : ℕ, x ^ n * c * (x ^ n)⁻¹ = c ^ (j ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc x ^ (n + 1) * c * (x ^ (n + 1))⁻¹ = x * (x ^ n * c * (x ^ n)⁻¹) * x⁻¹ := by group
        _ = x * c ^ (j ^ n) * x⁻¹ := by rw [ih]
        _ = (x * c * x⁻¹) ^ (j ^ n) := conj_zpow.symm
        _ = c ^ (j ^ (n + 1)) := by rw [hj, ← zpow_mul, pow_succ, mul_comm]
  have h1 : c ^ (j ^ p - 1) = 1 := by
    have := hit p
    rw [hx] at this
    rw [zpow_sub, zpow_one, ← this]
    simp
  have h2 : (p : ℤ) ∣ j ^ p - 1 := by
    have := (orderOf_dvd_iff_zpow_eq_one (x := c) (i := j ^ p - 1)).mpr h1
    rwa [hc] at this
  have h3 : ((j : ZMod p)) = 1 := by
    have h4 : (((j ^ p - 1 : ℤ)) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
    push_cast at h4
    rw [ZMod.pow_card] at h4
    exact sub_eq_zero.mp h4
  have h5 : (p : ℤ) ∣ j - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h3, sub_self]
  have h6 : c ^ (j - 1) = 1 :=
    (orderOf_dvd_iff_zpow_eq_one (x := c) (i := j - 1)).mp (by rwa [hc])
  have h7 : x * c * x⁻¹ = c := by
    rw [hj]
    have : c ^ j = c ^ (j - 1) * c := by rw [← zpow_add_one]; simp
    rw [this, h6, one_mul]
  calc x * c = x * c * x⁻¹ * x := by group
    _ = c * x := by rw [h7]

theorem commute_of_sq_commute {G : Type*} [Group G] {g x : G}
    (hg : Odd (orderOf g)) (h : Commute (g ^ 2) x) : Commute g x := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := g) (n := 2) hg.coprime_two_right.symm
  rw [← hm]
  exact h.pow_left m

theorem congr_ne_one_and_sq_eq_one {G H : Type*} [Group G] [Group H] (ψ : G ≃* H)
    {α : MulAut G} (hα : orderOf α = 2) :
    MulAut.congr ψ α ≠ 1 ∧ MulAut.congr ψ α ^ 2 = 1 := by
  rw [← MulEquiv.orderOf_eq (MulAut.congr ψ) α] at hα
  exact ⟨fun h => by rw [h, orderOf_one] at hα; omega, hα ▸ pow_orderOf_eq_one _⟩

theorem conjNormal_mul_self {A : Type*} [Group A] {W : Subgroup A} [W.Normal] {a : A}
    (ha : orderOf a = 2) :
    (MulAut.conjNormal a : MulAut W) * MulAut.conjNormal a = 1 := by
  rw [← map_mul, ← sq, ← ha, pow_orderOf_eq_one, map_one]

theorem conj_eq_or_eq_inv {G : Type*} [Group G] {x h : G} (hx : orderOf x = 3)
    (hh : h ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G)) :
    h * x * h⁻¹ = x ∨ h * x * h⁻¹ = x⁻¹ := by
  have hmem : h * x * h⁻¹ ∈ Subgroup.zpowers x :=
    (Subgroup.mem_normalizer_iff.1 hh x).1 (Subgroup.mem_zpowers x)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  have e : h * x * h⁻¹ = x ^ (k % 3) := by
    rw [← hk, ← zpow_mod_orderOf, hx]
    norm_num
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk3 with h0 | h1 | h2
  · exfalso
    rw [h0, zpow_zero] at e
    have hx1 : x = 1 := conj_eq_one_iff.1 e
    rw [hx1, orderOf_one] at hx
    omega
  · left
    rw [e, h1, zpow_one]
  · right
    have hx3 : x ^ 3 = 1 := by
      rw [← hx]
      exact pow_orderOf_eq_one x
    rw [e, h2, eq_inv_iff_mul_eq_one, zpow_two, ← pow_three', hx3]

open Subgroup in
theorem conj_eq_or_inv {G : Type*} [Group G] {y u : G} {p : ℕ}
    (hp : p.Prime) (hy : orderOf y = p) (hu : u * u = 1) (hN : u * y * u⁻¹ ∈ zpowers y) :
    u * y * u⁻¹ = y ∨ u * y * u⁻¹ = y⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hN
  have h1 : y ^ (k * k) = y := by
    have h0 : u * (u * y * u⁻¹) * u⁻¹ = y := by
      calc u * (u * y * u⁻¹) * u⁻¹ = (u * u) * y * (u * u)⁻¹ := by group
        _ = y := by rw [hu]; group
    have h2 : u * y ^ k * u⁻¹ = (u * y * u⁻¹) ^ k := conj_zpow.symm
    rw [← hk, h2, ← hk, ← zpow_mul] at h0
    exact h0
  have h3 : y ^ (k * k - 1) = 1 := by rw [zpow_sub_one, h1, mul_inv_cancel]
  have h4 : (p : ℤ) ∣ k * k - 1 := by
    rw [← hy]
    exact orderOf_dvd_iff_zpow_eq_one.mpr h3
  have h5 : (p : ℤ) ∣ (k - 1) * (k + 1) := by
    convert h4 using 1
    ring
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h5 with h | h
  · left
    have h6 : y ^ (k - 1) = 1 := by
      rw [← hy] at h
      exact orderOf_dvd_iff_zpow_eq_one.mp h
    rw [← hk, ← sub_add_cancel k 1, zpow_add_one, h6, one_mul]
  · right
    have h6 : y ^ (k + 1) = 1 := by
      rw [← hy] at h
      exact orderOf_dvd_iff_zpow_eq_one.mp h
    rw [← hk]
    exact eq_inv_of_mul_eq_one_left (by rw [← zpow_add_one]; exact h6)

theorem conj_of_odd {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hodd : Odd (orderOf (a * b))) : ∃ k : ℕ, (a * b) ^ k * a * ((a * b) ^ k)⁻¹ = b := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k, ?_⟩
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h0 : a * (a * b) ^ k * a⁻¹ = ((a * b)⁻¹) ^ k := by
    rw [← conj_pow]
    congr 1
    rw [mul_inv_rev, hainv, hbinv]
    calc a * (a * b) * a = (a * a) * b * a := by group
      _ = b * a := by rw [ha, one_mul]
  have h1 : a * ((a * b) ^ k)⁻¹ * a⁻¹ = (a * b) ^ k := by
    calc a * ((a * b) ^ k)⁻¹ * a⁻¹ = (a * (a * b) ^ k * a⁻¹)⁻¹ := by group
      _ = (((a * b)⁻¹) ^ k)⁻¹ := by rw [h0]
      _ = (a * b) ^ k := by rw [inv_pow, inv_inv]
  have h2 : (a * b) ^ (2 * k) = (a * b)⁻¹ := by
    have h3 : (a * b) ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one _
    rw [pow_succ] at h3
    exact eq_inv_of_mul_eq_one_left h3
  calc (a * b) ^ k * a * ((a * b) ^ k)⁻¹ =
      (a * b) ^ k * (a * ((a * b) ^ k)⁻¹ * a⁻¹) * a := by group
    _ = (a * b) ^ k * (a * b) ^ k * a := by rw [h1]
    _ = (a * b) ^ (2 * k) * a := by rw [two_mul, pow_add]
    _ = (a * b)⁻¹ * a := by rw [h2]
    _ = b := by rw [mul_inv_rev, hainv, hbinv, mul_assoc, ha, mul_one]

theorem cover_pair_facts {X Y : Type} [Group X] [Group Y] (π : Y →* X)
    (hker : ∀ z ∈ π.ker, z ^ 4 = 1) {a b : Y} (ha3 : a ^ 3 = 1) (ha1 : a ≠ 1) (hb3 : b ^ 3 = 1)
    (hab : a * b = b * a) (hbn : b ∉ Subgroup.zpowers a) :
    orderOf (π a) = 3 ∧ π b ^ 3 = 1 ∧ π a * π b = π b * π a ∧ π b ∉ Subgroup.zpowers (π a) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ w : Y, π w = 1 → w ^ 3 = 1 → w = 1 := by
    intro w hw hw3
    have h4 : w ^ 4 = 1 := hker w (MonoidHom.mem_ker.mpr hw)
    have h1 : w ^ Nat.gcd 3 4 = 1 := pow_gcd_eq_one.mpr ⟨hw3, h4⟩
    rw [show Nat.gcd 3 4 = 1 by norm_num, pow_one] at h1
    exact h1
  have hx3 : π a ^ 3 = 1 := by rw [← map_pow, ha3, map_one]
  have hx1 : π a ≠ 1 := fun h => ha1 (key a h ha3)
  have hy3 : π b ^ 3 = 1 := by rw [← map_pow, hb3, map_one]
  have hc : π a * π b = π b * π a := by rw [← map_mul, ← map_mul, hab]
  have hn : π b ∉ Subgroup.zpowers (π a) := by
    intro hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hw : π ((a ^ k)⁻¹ * b) = 1 := by
      rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
    have hak : (a ^ k) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha3, one_zpow]
    have hcomm : Commute (a ^ k)⁻¹ b := ((show Commute a b from hab).zpow_left k).inv_left
    have hw3 : ((a ^ k)⁻¹ * b) ^ 3 = 1 := by
      rw [hcomm.mul_pow, inv_pow, hak, inv_one, one_mul, hb3]
    exact hbn (Subgroup.mem_zpowers_iff.mpr ⟨k, inv_mul_eq_one.mp (key _ hw hw3)⟩)
  exact ⟨orderOf_eq_prime hx3 hx1, hy3, hc, hn⟩

theorem cyclic_cases {G : Type*} [Group G] (element : G) (horder : orderOf element = 2)
    (member : G) (hmember : member ∈ Subgroup.zpowers element) : member = 1 ∨ member = element := by
  obtain ⟨exponent, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmember
  have hmod := zpow_mod_orderOf element exponent
  rw [horder] at hmod
  change element ^ (exponent % 2) = element ^ exponent at hmod
  have hcases : exponent % 2 = 0 ∨ exponent % 2 = 1 := by omega
  rcases hcases with hzero | hone
  · left
    rw [← hmod, hzero, zpow_zero]
  · right
    rw [← hmod, hone, zpow_one]

theorem dvd_add_one_of_orderOf_eq_two {p q : ℕ} (hp : p.Prime)
    (he : orderOf ((q : ℕ) : ZMod p) = 2) : p ∣ q + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (q : ZMod p)
  have h2 : x ^ 2 = 1 := by rw [← he]; exact pow_orderOf_eq_one x
  have h1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at he; omega
  have : (x - 1) * (x + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact h)

theorem dvd_card_units {M : Type*} [Monoid M] (S : Submonoid M) {X : M}
    (hX : X ∈ S) {q : ℕ} (hq : q.Prime) (hpow : X ^ q = 1) (hne : X ≠ 1) :
    q ∣ Nat.card Sˣ := by
  have : Fact q.Prime := ⟨hq⟩
  have h : (⟨X, hX⟩ : S) ^ q = 1 := Subtype.ext (by simpa using hpow)
  let u : Sˣ := Units.ofPowEqOne _ q h hq.ne_zero
  have hu : u ≠ 1 := fun h1 => hne (by simpa [u] using congrArg (fun v : Sˣ => ((v : S) : M)) h1)
  rw [← orderOf_eq_prime (Units.pow_ofPowEqOne _ _) hu]
  exact orderOf_dvd_natCard u

theorem dvd_sq_add_add_one_of_orderOf {p q : ℕ} (hp : p.Prime) (he : orderOf ((q : ℕ) : ZMod p) = 3) :
    p ∣ q ^ 2 + q + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (q : ZMod p)
  have h3 : x ^ 3 = 1 := by rw [← he]; exact pow_orderOf_eq_one x
  have h1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at he; omega
  have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact h)

theorem dvd_sq_add_one_of_orderOf {p q : ℕ} (hp : p.Prime) (he : orderOf ((q : ℕ) : ZMod p) = 4) :
    p ∣ q ^ 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (q : ZMod p)
  have h4 : x ^ 4 = 1 := by rw [← he]; exact pow_orderOf_eq_one x
  have h1 : x ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [he] at this
    omega
  have : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact h)

theorem dvd_sq_sub_add_one_of_orderOf {p q : ℕ} (hp : p.Prime) (he : orderOf ((q : ℕ) : ZMod p) = 6) :
    p ∣ q ^ 2 - q + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (q : ZMod p)
  have h6 : x ^ 6 = 1 := by rw [← he]; exact pow_orderOf_eq_one x
  have h3 : x ^ 3 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [he] at this
    omega
  have h2 : x + 1 ≠ 0 := fun h => by
    have : x ^ 2 = 1 := by linear_combination (x - 1) * h
    have := orderOf_dvd_of_pow_eq_one this
    rw [he] at this
    omega
  have hq : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have hq3 : (x ^ 3 - 1) * (x ^ 3 + 1) = 0 := by linear_combination h6
  have h3' : x ^ 3 + 1 = 0 := by
    rcases mul_eq_zero.1 hq3 with h | h
    · exact absurd (sub_eq_zero.1 h) h3
    · exact h
  have : (x + 1) * (x ^ 2 - x + 1) = 0 := by linear_combination h3'
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_add, Nat.cast_sub hq]
    push_cast
    exact h

theorem dvd_sub_one_of_orderOf_eq_one' {p q : ℕ} (hq : 1 ≤ q)
    (h : orderOf ((q : ℕ) : ZMod p) = 1) : p ∣ q - 1 := by
  rw [orderOf_eq_one_iff] at h
  have : ((q - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hq, Nat.cast_one, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (q - 1) p).1 this

open Subgroup in
theorem eq_of_mem_zpowers_of_ne_one {L : Type*} [Group L] {t x : L} (ht : orderOf t = 2)
    (hx : x ∈ zpowers t) (hx1 : x ≠ 1) : x = t := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
  rw [← zpow_mod_orderOf, ht] at hx1 ⊢
  have h2 : k % ((2 : ℕ) : ℤ) = 0 ∨ k % ((2 : ℕ) : ℤ) = 1 := by omega
  rcases h2 with h | h
  · rw [h, zpow_zero] at hx1; exact absurd rfl hx1
  · rw [h, zpow_one]

theorem eq_of_mem_zpowers_of_orderOf_eq_three {G : Type*} [Group G] {x y : G} (hx : orderOf x = 3)
    (hy : y ∈ Subgroup.zpowers x) : y = 1 ∨ y = x ∨ y = x * x := by
  classical
  have hfin : IsOfFinOrder x := by
    rw [← orderOf_pos_iff, hx]
    norm_num
  rw [hfin.mem_zpowers_iff_mem_range_orderOf, hx] at hy
  simp only [Finset.mem_image, Finset.mem_range] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  interval_cases k
  · exact Or.inl (pow_zero _)
  · exact Or.inr (Or.inl (pow_one _))
  · exact Or.inr (Or.inr (pow_two _))

theorem eq_of_orderOf_two_of_isCyclic {A : Type*} [Group A] [Finite A] [IsCyclic A] {x y : A}
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hd : 2 ∣ Fintype.card A := hx ▸ orderOf_dvd_card
  have hcard := IsCyclic.card_orderOf_eq_totient hd
  rw [Nat.totient_two] at hcard
  exact Finset.card_le_one.1 hcard.le x (by simp [hx]) y (by simp [hy])

theorem eq_one_of_fixed_orderOf_five {V : Type*} [Group V] [Finite V]
    (hV : Nat.card V = 16) {g : MulAut V} (hg : orderOf g = 5) {v : V} (hv : g v = v) :
    v = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set P := Subgroup.zpowers g with hPdef
  have hP : IsPGroup 5 P := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  let F : Subgroup V :=
    { carrier := {w | g w = w}
      mul_mem' := fun {a b} ha hb => by
        show g (a * b) = a * b
        rw [map_mul, show g a = a from ha, show g b = b from hb]
      one_mem' := map_one g
      inv_mem' := fun {a} ha => by
        show g a⁻¹ = a⁻¹
        rw [map_inv, show g a = a from ha] }
  have hfix : MulAction.fixedPoints P V = (F : Set V) := by
    ext w
    constructor
    · intro hw
      exact hw ⟨g, Subgroup.mem_zpowers g⟩
    · intro hw
      rintro ⟨h, hh⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      have hw' : g w = w := hw
      show (g ^ k) w = w
      have key : ∀ n : ℕ, (g ^ n) w = w := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, MulAut.mul_apply, hw', ih]
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · rw [zpow_natCast]
        exact key n
      · rw [zpow_neg, zpow_natCast]
        calc (g ^ n)⁻¹ w = (g ^ n)⁻¹ ((g ^ n) w) := by rw [key n]
          _ = w := MulAut.inv_apply_self _ _ _
  have hmod := hP.card_modEq_card_fixedPoints V
  rw [hfix, hV] at hmod
  have hcF : Nat.card (F : Set V) = Nat.card F := rfl
  rw [hcF] at hmod
  have hdvd : Nat.card F ∣ 2 ^ 4 := by
    have := Subgroup.card_subgroup_dvd_card F
    rw [hV] at this
    simpa using this
  obtain ⟨k, hk, hkF⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  interval_cases k
  ·
    have hF : F = ⊥ := Subgroup.eq_bot_of_card_eq F (by rw [hkF, pow_zero])
    have hvF : v ∈ F := hv
    rw [hF] at hvF
    exact hvF
  · rw [hkF] at hmod
    norm_num [Nat.ModEq] at hmod
  · rw [hkF] at hmod
    norm_num [Nat.ModEq] at hmod
  · rw [hkF] at hmod
    norm_num [Nat.ModEq] at hmod
  ·
    exfalso
    have hF : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hkF, hV]; norm_num)
    have hg1 : g = 1 := MulEquiv.ext fun w => by
      have hw : w ∈ F := by rw [hF]; trivial
      exact hw
    rw [hg1, orderOf_one] at hg
    norm_num at hg

theorem eq_one_of_odd_of_mul_self {M : Type*} [Group M] {x : M} (hodd : Odd (orderOf x))
    (h2 : x * x = 1) : x = 1 := by
  have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h2])
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact orderOf_eq_one_iff.mp h
  · rw [h] at hodd
    exact absurd hodd (by decide)

theorem eq_one_of_odd_of_sq_eq_one {G : Type*} [Monoid G] {x : G}
    (hx : Odd (orderOf x)) (h2 : x ^ 2 = 1) : x = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2) with h1 | h1
  · exact orderOf_eq_one_iff.mp h1
  · rw [h1] at hx
    exact absurd (Nat.odd_iff.mp hx) (by norm_num)

theorem eq_one_of_pow_eight {P : Type*} [Group P] {p : P} (hodd : Odd (orderOf p))
    (h8 : p ^ 8 = 1) : p = 1 := by
  have hd : orderOf p ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one h8
  exact orderOf_eq_one_iff.mp ((hodd.coprime_two_right.pow_right 3).eq_one_of_dvd hd)

theorem eq_one_of_pow_prime {K : Type*} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hnd : ¬ p ∣ Nat.card K) {u : K} (hu : u ^ p = 1) : u = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  have := orderOf_eq_prime hu h
  exact hnd (this ▸ orderOf_dvd_natCard u)

theorem eq_one_of_two_pow_of_odd {G : Type*} [Group G] {y : G} {k : ℕ}
    (hk : y ^ 2 ^ k = 1) (hy : Odd (orderOf y)) : y = 1 := by
  have hdvd := orderOf_dvd_of_pow_eq_one hk
  have hcop : Nat.Coprime (orderOf y) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hy)
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hcop hdvd)

open Subgroup in
theorem eq_or_eq_inv_of_mem_zpowers_of_orderOf_eq_three {X : Type*} [Group X] {s y : X} (hs : orderOf s = 3)
    (hy : y ∈ zpowers s) (hy1 : y ≠ 1) : y = s ∨ y = s⁻¹ := by
  classical
  have hfin : IsOfFinOrder s := orderOf_pos_iff.mp (by rw [hs]; norm_num)
  rw [hfin.mem_zpowers_iff_mem_range_orderOf, hs, Finset.mem_image] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  have hs3 : s ^ 3 = 1 := hs ▸ pow_orderOf_eq_one s
  rw [Finset.mem_range] at hk
  interval_cases k
  · exact absurd (pow_zero s) hy1
  · exact Or.inl (pow_one s)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hs3]))

open scoped Pointwise in
open Subgroup in
theorem eq_or_eq_inv_of_orderOf_eq_four {G : Type*} [Group G] {x u : G} (hx4 : orderOf x = 4)
    (hu : u ∈ zpowers x) (hu4 : orderOf u = 4) : u = x ∨ u = x⁻¹ := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hu
  rw [← zpow_mod_orderOf, hx4] at hu4 ⊢
  have h0 : 0 ≤ i % ((4 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have h4 : i % ((4 : ℕ) : ℤ) < 4 := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, i % ((4 : ℕ) : ℤ) = r := ⟨(i % ((4 : ℕ) : ℤ)).toNat, by omega⟩
  rw [hr] at hu4 ⊢
  have hr4 : r < 4 := by omega
  rw [zpow_natCast] at hu4 ⊢
  have hx4' : x ^ 4 = 1 := by rw [← hx4, pow_orderOf_eq_one]
  interval_cases r
  · rw [pow_zero, orderOf_one] at hu4; norm_num at hu4
  · exact Or.inl (pow_one x)
  · exfalso
    have h2 : (x ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hx4'
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hu4] at this
    norm_num at this
  · right
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hx4']

theorem eq_or_eq_inv_of_orderOf_three {Γ : Type} [Group Γ] {y x : Γ} (hy : orderOf y = 3)
    (hx : x ∈ Subgroup.zpowers y) (hx1 : x ≠ 1) : x = y ∨ x = y⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_mod_orderOf, hy] at hx1 ⊢
  have hk3 : k % (3 : ℕ) = 0 ∨ k % (3 : ℕ) = 1 ∨ k % (3 : ℕ) = 2 := by omega
  have hy3 : y ^ 3 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  rcases hk3 with h | h | h <;> rw [h] at hx1 ⊢
  · simp at hx1
  · left; simp
  · right
    have : y ^ (2 : ℤ) = y⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← zpow_add_one]
      exact_mod_cast hy3
    exact this

theorem eq_or_eq_of_relIndex_prime {Γ : Type*} [Group Γ] {A B C : Subgroup Γ} (hAB : A ≤ B)
    (hBC : B ≤ C) (hp : (A.relIndex C).Prime) : B = A ∨ B = C := by
  have h := Subgroup.relIndex_mul_relIndex A B C hAB hBC
  rw [← h] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨-, h1⟩ | ⟨-, h1⟩
  · right
    exact le_antisymm hBC (Subgroup.relIndex_eq_one.mp h1)
  · left
    exact le_antisymm (Subgroup.relIndex_eq_one.mp h1) hAB

theorem eq_pow_mul_self_of_odd {H : Type} [Group H] {g : H} (hg : Odd (orderOf g)) :
    ∃ k : ℕ, g = (g * g) ^ k := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n + 1, ?_⟩
  have h1 : g ^ (orderOf g) = 1 := pow_orderOf_eq_one g
  calc g = g ^ (orderOf g + 1) := by rw [pow_succ, h1, one_mul]
    _ = (g * g) ^ (n + 1) := by
      rw [← sq, ← pow_mul, hn]
      congr 1

theorem equiv_orderOf {G S : Type*} [Group G] [Group S]
    (f : G ≃* S) (g : G) : orderOf (f g) = orderOf g :=
  orderOf_injective f.toMonoidHom f.injective g

theorem excRest_dvd_sq_sub_one {p q : ℕ} (hq : 1 ≤ q)
    (h : orderOf ((q : ℕ) : ZMod p) ∣ 2) : p ∣ q ^ 2 - 1 := by
  have hsq : ((q : ℕ) : ZMod p) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow,
    Nat.cast_one, hsq, sub_self]

theorem exists_conj_mem_of_orderOf_prime {G : Type*} [Group G] [Finite G] (p n : ℕ)
    [hp : Fact p.Prime] (Q : Subgroup G) (hQ : Nat.card Q = p ^ n)
    (hG : ¬ p ^ (n + 1) ∣ Nat.card G) {g : G} (hg : orderOf g = p) :
    ∃ h : G, h⁻¹ * g * h ∈ Q := by
  have hGne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization p = n := by
    have h3 : p ^ n ∣ Nat.card G := hQ ▸ Subgroup.card_subgroup_dvd_card Q
    have a := (Nat.Prime.pow_dvd_iff_le_factorization hp.out hGne).mp h3
    have b : ¬ n + 1 ≤ (Nat.card G).factorization p := fun h =>
      hG ((Nat.Prime.pow_dvd_iff_le_factorization hp.out hGne).mpr h)
    omega
  let P₀ : Sylow p G := Sylow.ofCard Q (by rw [hQ, hfac])
  have hpg : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg]; simp)
  obtain ⟨P', hP'⟩ := hpg.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G P₀ P'
  refine ⟨h, ?_⟩
  have hgP' : g ∈ (P' : Subgroup G) := hP' (Subgroup.mem_zpowers g)
  have : (P' : Subgroup G) = (h • P₀ : Sylow p G) := by rw [hh]
  rw [this, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgP'
  exact hgP'

theorem exists_eq_pow_sq {G : Type*} [Group G] {n : G} (h : Odd (orderOf n)) :
    ∃ k : ℕ, n = (n * n) ^ k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  rw [← pow_two, ← pow_mul]
  have : 2 * (k + 1) = orderOf n + 1 := by omega
  rw [this, pow_succ, pow_orderOf_eq_one, one_mul]

theorem exists_fixedPoint_of_iterate_eq_id {S : Type*} [Finite S] {p : ℕ} (hp : p.Prime)
    (φ : S → S) (hφ : φ^[p] = id) (hS : ¬ p ∣ Nat.card S) : ∃ s, φ s = s := by
  classical
  have := Fintype.ofFinite S
  have : Fact p.Prime := ⟨hp⟩
  let f : Function.End S := φ
  have hf : f ^ p ^ 1 = 1 := by
    rw [pow_one]
    exact hφ
  have h := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := p) (n := 1) hf
  by_contra hno
  have h0 : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨s, hs⟩ => hno ⟨s, hs⟩⟩
  rw [h0] at h
  apply hS
  rw [Nat.card_eq_fintype_card]
  exact (Nat.modEq_zero_iff_dvd.mp h)

theorem exists_odd_order_preimage {A B : Type*} [Group A] [Group B] [Finite A] (f : A →* B)
    (x : A) (hz : Odd (orderOf (f x))) : ∃ y : A, Odd (orderOf y) ∧ f y = f x := by
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  have hcop : (2 ^ a).Coprime (orderOf (f x)) :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 hz)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(x ^ 2 ^ a) ^ m, ?_, by rw [map_pow, map_pow, hm]⟩
  have h1 : ((x ^ 2 ^ a) ^ m) ^ b = 1 := by
    rw [← pow_mul, ← pow_mul, show 2 ^ a * (m * b) = orderOf x * m by rw [hab]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  exact hb.of_dvd_nat (orderOf_dvd_of_pow_eq_one h1)

theorem exists_odd_pow_map_eq {G P : Type*} [Group G] [Finite G] [Group P] (f : G →* P)
    (x : G) (hodd : Odd (orderOf (f x))) :
    ∃ k : ℕ, Odd (orderOf (x ^ k)) ∧ f (x ^ k) = f x := by
  obtain ⟨a, c, hc, hord⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  have hy : Odd (orderOf (x ^ 2 ^ a)) := by
    have h1 : (x ^ 2 ^ a) ^ c = 1 := by rw [← pow_mul, ← hord, pow_orderOf_eq_one]
    exact hc.of_dvd_nat (orderOf_dvd_of_pow_eq_one h1)
  have hcop : Nat.Coprime (2 ^ a) (orderOf (f x)) :=
    Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hodd)
  obtain ⟨d, hd⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨2 ^ a * d, ?_, ?_⟩
  · rw [pow_mul]
    exact hy.of_dvd_nat (orderOf_pow_dvd d)
  · rw [pow_mul, map_pow, map_pow, hd]

theorem exists_odd_pow_two_pow {G : Type*} [Group G] [Finite G] (z : G) :
    ∃ m : ℕ, Odd m ∧ ∃ k : ℕ, orderOf (z ^ m) = 2 ^ k := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos z).ne'
  refine ⟨m, hm, k, ?_⟩
  rw [orderOf_pow_of_dvd hm.pos.ne' ⟨2 ^ k, by rw [hkm, mul_comm]⟩, hkm,
    Nat.mul_div_cancel _ hm.pos]

theorem exists_orderOf_eq_of_isCyclic {X : Type} [Group X] [Finite X] {D : Subgroup X}
    (hD : IsCyclic D) {m : ℕ} (hm : m ∣ Nat.card D) : ∃ d ∈ D, orderOf d = m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D)
  obtain ⟨k, hk⟩ := hm
  have hpos : 0 < Nat.card D := Nat.card_pos
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    omega
  refine ⟨((g ^ k : D) : X), (g ^ k).2, ?_⟩
  rw [Subgroup.orderOf_coe, orderOf_pow_of_dvd hk0 (by rw [hg, hk]; exact dvd_mul_left _ _), hg,
    hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]

theorem exists_orderOf_eq_of_odd_ker {G : Type*} [Group G] [Finite G] {B : Type*}
    [Group B] (φ : G →* B) (hker : Odd (Nat.card φ.ker)) {ξ : B} (hξ : ξ ∈ φ.range) {c : ℕ}
    (hξo : orderOf ξ = 2 ^ c) : ∃ x : G, φ x = ξ ∧ orderOf x = 2 ^ c := by
  obtain ⟨x₀, rfl⟩ := hξ
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨1, ?_, by rw [orderOf_one, pow_zero]⟩
    rw [pow_zero, orderOf_eq_one_iff] at hξo
    rw [map_one, hξo]
  set y := x₀ ^ (2 ^ c) with hy
  have hyker : y ∈ φ.ker := by
    rw [MonoidHom.mem_ker, hy, map_pow, ← hξo, pow_orderOf_eq_one]
  have hr : Odd (orderOf y) := by
    have h1 : orderOf (⟨y, hyker⟩ : φ.ker) ∣ Nat.card φ.ker := orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk] at h1
    exact Odd.of_dvd_nat hker h1
  have hcop : Nat.Coprime (orderOf y) (2 ^ c) :=
    Nat.Coprime.pow_right c (Nat.coprime_two_right.2 hr)
  have h2c : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h2c
  refine ⟨x₀ ^ (orderOf y * u), ?_, ?_⟩
  · rw [map_pow, ← pow_mod_orderOf, hξo, hu, pow_one]
  · have hx1 : (x₀ ^ (orderOf y * u)) ^ 2 ^ c = 1 := by
      rw [← pow_mul, mul_comm (orderOf y * u), pow_mul, ← hy, pow_mul, pow_orderOf_eq_one,
        one_pow]
    have hdvd1 : orderOf (x₀ ^ (orderOf y * u)) ∣ 2 ^ c := orderOf_dvd_of_pow_eq_one hx1
    have hdvd2 : 2 ^ c ∣ orderOf (x₀ ^ (orderOf y * u)) := by
      have h := orderOf_map_dvd φ (x₀ ^ (orderOf y * u))
      rwa [map_pow, ← pow_mod_orderOf, hξo, hu, pow_one, hξo] at h
    exact Nat.dvd_antisymm hdvd1 hdvd2

theorem exists_orderOf_eq_two_mk_eq {H : Type*} [Group H] [Finite H] (N : Subgroup H) [N.Normal]
    (hN : Odd (Nat.card ↥N)) {ub : H ⧸ N} (hub : orderOf ub = 2) :
    ∃ u : H, orderOf u = 2 ∧ (u : H ⧸ N) = ub := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective ub
  have h2 : 2 ∣ orderOf k := by
    rw [← hub]
    exact orderOf_map_dvd (QuotientGroup.mk' N) k
  have hsq : ((k : H ⧸ N)) ^ 2 = 1 := by
    rw [← hub]
    exact pow_orderOf_eq_one _
  have hk2 : k ^ 2 ∈ N :=
    (QuotientGroup.eq_one_iff (k ^ 2)).1 (by rw [QuotientGroup.mk_pow]; exact hsq)
  have hodd2 : Odd (orderOf (k ^ 2)) :=
    Odd.of_dvd_nat hN (Subgroup.orderOf_dvd_natCard N hk2)
  obtain ⟨m, hm⟩ := h2
  have hpos : 0 < orderOf k := orderOf_pos k
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  have hord2 : orderOf (k ^ 2) = m := by
    rw [orderOf_pow_of_dvd (by norm_num) ⟨m, hm⟩, hm]
    omega
  rw [hord2] at hodd2
  refine ⟨k ^ m, ?_, ?_⟩
  · rw [orderOf_pow_of_dvd hm0 ⟨2, by rw [hm]; ring⟩, hm]
    exact Nat.mul_div_cancel 2 (Nat.pos_of_ne_zero hm0)
  · obtain ⟨j, hj⟩ := hodd2
    rw [QuotientGroup.mk_pow, hj, pow_succ, pow_mul, hsq, one_pow, one_mul]

theorem exists_orderOf_nine_of_surjective {G : Type} [Group G] [Finite G] {H : Subgroup G}
    {I : Subgroup H} {L : Type*} [Group L] {ψ : I →* L} (hψ : Function.Surjective ψ) {c : L}
    (hc : orderOf c = 9) : ∃ x ∈ I.map H.subtype, orderOf x = 9 := by
  obtain ⟨y, rfl⟩ := hψ c
  have hdvd : 9 ∣ orderOf y := hc ▸ orderOf_map_dvd ψ y
  have hz : orderOf (y ^ (orderOf y / 9)) = 9 := orderOf_pow_orderOf_div (orderOf_pos y).ne' hdvd
  refine ⟨((y ^ (orderOf y / 9) : I) : H), ⟨_, (y ^ (orderOf y / 9)).2, rfl⟩, ?_⟩
  rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz]

theorem exists_orderOf_of_surjective {G : Type} [Group G] [Finite G] {H : Subgroup G}
    {I : Subgroup H} {L : Type*} [Group L] {ψ : I →* L} (hψ : Function.Surjective ψ) {c : L}
    {n : ℕ} (hc : orderOf c = n) : ∃ x ∈ I.map H.subtype, orderOf x = n := by
  obtain ⟨y, rfl⟩ := hψ c
  have hdvd : n ∣ orderOf y := hc ▸ orderOf_map_dvd ψ y
  have hz : orderOf (y ^ (orderOf y / n)) = n := orderOf_pow_orderOf_div (orderOf_pos y).ne' hdvd
  refine ⟨((y ^ (orderOf y / n) : I) : H), ⟨_, (y ^ (orderOf y / n)).2, rfl⟩, ?_⟩
  rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz]

theorem exists_orderOf_pow_of_pow_eq_one {G : Type} [Group G] {g : G} {n : ℕ}
    (h : g ^ (2 ^ n) = 1) : ∃ k : ℕ, orderOf g = 2 ^ k := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h)
  exact ⟨k, hk⟩

open Subgroup in
set_option linter.unusedSectionVars false in
theorem exists_perfect_le_of_mulEquiv_of_forall {G : Type*} [Group G] {L : Subgroup G}
    {C : Type*} [Group C] (e : L ≃* C)
    (hC : ∀ w : C, orderOf w = 2 → ∃ P : Subgroup C, ⁅P, P⁆ = P ∧ w ∈ P ∧
      P ≤ centralizer ({w} : Set C)) :
    ∀ w ∈ L, orderOf w = 2 → ∃ P : Subgroup G, ⁅P, P⁆ = P ∧ w ∈ P ∧ P ≤ L ∧
      P ≤ centralizer ({w} : Set G) := by
  intro w hwL hw
  set φ : C →* G := L.subtype.comp e.symm.toMonoidHom with hφdef
  have hwC : orderOf (e ⟨w, hwL⟩) = 2 := by
    rw [MulEquiv.orderOf_eq, orderOf_mk, hw]
  obtain ⟨P, hP, hwP, hPc⟩ := hC _ hwC
  have hφw : φ (e ⟨w, hwL⟩) = w := by simp [hφdef]
  refine ⟨P.map φ, by rw [← map_commutator, hP], ⟨_, hwP, hφw⟩, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (e.symm p).2
  · rintro _ ⟨p, hp, rfl⟩
    have h := mem_centralizer_singleton_iff.1 (hPc hp)
    simpa [mem_centralizer_singleton_iff, hφw] using h.map φ

theorem exists_pow_eq_of_commute_coprime {X : Type*} [Group X] {x z : X} (hc : Commute x z)
    (hcop : (orderOf x).Coprime (orderOf z)) : ∃ k : ℕ, (x * z) ^ k = x := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨k, ?_⟩
  rw [hc.mul_pow, (pow_eq_pow_iff_modEq.mpr hk1 : x ^ k = x ^ 1),
    (pow_eq_pow_iff_modEq.mpr hk2 : z ^ k = z ^ 0), pow_one, pow_zero, mul_one]

theorem exists_pow_eq_of_pow_three_eq_one {Γ : Type*} [Group Γ] [Finite Γ] [IsCyclic Γ]
    {σ δ : Γ} (hσ : orderOf σ = 3) (hδ : δ ^ 3 = 1) : ∃ k : ℕ, k < 3 ∧ δ = σ ^ k := by
  classical
  have := Fintype.ofFinite Γ
  set S := Finset.univ.filter (fun x : Γ => x ^ 3 = 1) with hS
  have hle : S.card ≤ 3 := IsCyclic.card_pow_eq_one_le (by norm_num)
  have hσ3 : σ ^ 3 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one σ
  set T : Finset Γ := {1, σ, σ ^ 2} with hT
  have hσ1 : σ ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hσ; norm_num at hσ
  have hσ2 : σ ^ 2 ≠ 1 := fun h1 => by
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hσ] at this
    norm_num at this
  have hσσ : σ ≠ σ ^ 2 := fun h1 => by
    apply hσ1
    have h2 : σ * σ = σ * 1 := by rw [← sq, ← h1, mul_one]
    exact mul_left_cancel h2
  have hTc : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem, Finset.card_pair hσσ]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hσ1, Ne.symm hσ2⟩
  have hTS : T ⊆ S := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact one_pow 3
    · exact hσ3
    · rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hσ3, one_pow]
  have hST : S = T := (Finset.eq_of_subset_of_card_le hTS (by rw [hTc]; exact hle)).symm
  have hδS : δ ∈ S := by simp [hS, hδ]
  rw [hST] at hδS
  simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hδS
  rcases hδS with h | h | h
  · exact ⟨0, by norm_num, by rw [h, pow_zero]⟩
  · exact ⟨1, by norm_num, by rw [h, pow_one]⟩
  · exact ⟨2, by norm_num, h⟩

theorem exists_pow_lt_three {G : Type*} [Group G] {x v : G} (hx : orderOf x = 3)
    (hv : v ∈ Subgroup.zpowers x) : ∃ a < 3, x ^ a = v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  refine ⟨(k % 3).toNat, by omega, ?_⟩
  have h := zpow_mod_orderOf x k
  rw [hx] at h
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← h]
  norm_num

theorem exists_pow_odd_order {Y Z : Type*} [Group Y] [Group Z] [Finite Y] (π : Y →* Z) (q : Y)
    (hz : Odd (orderOf (π q))) : ∃ k : ℕ, Odd (orderOf (q ^ k)) ∧ π (q ^ k) = π q := by
  have hq0 : orderOf q ≠ 0 := (orderOf_pos q).ne'
  obtain ⟨a, m, hm, ho⟩ := Nat.exists_eq_two_pow_mul_odd hq0
  set r := orderOf (π q) with hr
  have hcop : Nat.Coprime (2 ^ a) r :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hz)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 0 1
  refine ⟨k, ?_, ?_⟩
  · have h2a : 2 ^ a ∣ k := (Nat.modEq_zero_iff_dvd).1 hk1
    obtain ⟨t, ht⟩ := h2a
    have hkm : k * m = orderOf q * t := by rw [ht, ho]; ring
    have hdvd : orderOf (q ^ k) ∣ m := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, hkm, pow_mul, pow_orderOf_eq_one, one_pow]
    exact Odd.of_dvd_nat hm hdvd
  · rw [map_pow]
    calc π q ^ k = π q ^ (k % r) := (pow_mod_orderOf _ _).symm
      _ = π q ^ (1 % r) := by rw [hk2]
      _ = π q ^ 1 := pow_mod_orderOf _ _
      _ = π q := pow_one _

theorem exists_pow_sq_eq_of_odd {G : Type*} [Group G] {j : G} (hj : Odd (orderOf j)) :
    ∃ k : ℕ, (j ^ k) ^ 2 = j := by
  obtain ⟨m, hm⟩ := hj
  refine ⟨m + 1, ?_⟩
  rw [← pow_mul, show (m + 1) * 2 = orderOf j + 1 by omega, pow_succ, pow_orderOf_eq_one,
    one_mul]

theorem exists_sub_card_pow {G : Type*} [Group G] [Finite G] {p m k : ℕ} (hp : p.Prime)
    {A : Subgroup G} (hA : Nat.card A = p ^ m) (hk : k ≤ m) :
    ∃ E : Subgroup G, E ≤ A ∧ Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, hD⟩ := Sylow.exists_subgroup_card_pow_prime p
    (show p ^ k ∣ Nat.card A by rw [hA]; exact pow_dvd_pow p hk)
  refine ⟨D.map A.subtype, Subgroup.map_subtype_le D, ?_⟩
  rw [Subgroup.card_map_of_injective A.subtype_injective]
  exact hD

theorem exists_two_gen_of_card_sq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (F : Subgroup G) (hF : Nat.card F = p ^ 2) (hexp : ∀ x ∈ F, x ^ p = 1) :
    ∃ x1 ∈ F, ∃ x2 ∈ F, F = Subgroup.closure {x1, x2} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; exact pow_ne_zero 2 hp.ne_zero)
  have hp12 : p < p ^ 2 := by nlinarith [hp.one_lt]
  obtain ⟨x1, hx1F, hx1⟩ : ∃ x ∈ F, x ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hbot : F = ⊥ := (Subgroup.eq_bot_iff_forall F).2 hcon
    rw [hbot, Subgroup.card_bot] at hF
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  have hord : orderOf x1 = p := orderOf_eq_prime (hexp x1 hx1F) hx1
  have : Finite (Subgroup.zpowers x1) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hord]; exact hp.ne_zero)
  obtain ⟨x2, hx2F, hx2⟩ : ∃ x2 ∈ F, x2 ∉ Subgroup.zpowers x1 := by
    by_contra hcon
    push Not at hcon
    have hle := Subgroup.card_le_of_le (show F ≤ Subgroup.zpowers x1 from fun x hx => hcon x hx)
    rw [hF, Nat.card_zpowers, hord] at hle
    omega
  refine ⟨x1, hx1F, x2, hx2F, ?_⟩
  set C := Subgroup.closure ({x1, x2} : Set G) with hCdef
  have hCF : C ≤ F := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (rfl | rfl)
    · exact hx1F
    · exact hx2F
  have hZC : Subgroup.zpowers x1 ≤ C :=
    (Subgroup.zpowers_le).2 (Subgroup.subset_closure (Or.inl rfl))
  have hx2C : x2 ∈ C := Subgroup.subset_closure (Or.inr rfl)
  have hlt : Subgroup.zpowers x1 < C := lt_of_le_of_ne hZC fun h => hx2 (h ▸ hx2C)
  have : Finite C := Finite.of_injective (Subgroup.inclusion hCF) (Subgroup.inclusion_injective _)
  have h1 := Subgroup.card_lt_of_lt hlt
  rw [Nat.card_zpowers, hord] at h1
  have h2 : Nat.card C ∣ p ^ 2 := hF ▸ Subgroup.card_dvd_of_le hCF
  obtain ⟨k, hk, hkC⟩ := (Nat.dvd_prime_pow hp).1 h2
  rw [hkC] at h1
  have hk2 : k = 2 := by
    have hk1 : 1 < k := by
      have h1' : p ^ 1 < p ^ k := by rwa [pow_one]
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 h1'
    omega
  exact (Subgroup.eq_of_le_of_card_ge hCF (by rw [hF, hkC, hk2])).symm

theorem fendel_ne_one {H : Type*} [Group H] {x : H} (hx : orderOf x = 2) : x ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at hx
  omega

theorem hyperplane_sup_eq_top {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {D E : Subgroup G} (hD : D.index = p) (hE : E.index = p) (hDE : D ≠ E) : D ⊔ E = ⊤ := by
  have h := Subgroup.relIndex_mul_index (le_sup_left : D ≤ D ⊔ E)
  rw [hD] at h
  rcases (Nat.dvd_prime hp).mp (Dvd.intro_left _ h) with h1 | h1
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    rw [h1] at h
    have hrel : D.relIndex (D ⊔ E) = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (h.trans (one_mul p).symm)
    have hED : E ≤ D := le_sup_right.trans (Subgroup.relIndex_eq_one.mp hrel)
    have h2 := Subgroup.relIndex_mul_index hED
    rw [hD, hE] at h2
    have hrel2 : E.relIndex D = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (h2.trans (one_mul p).symm)
    exact hDE (le_antisymm (Subgroup.relIndex_eq_one.mp hrel2) hED)

theorem inf_eq_bot_of_card_prime {X : Type*} [Group X] [Finite X] {A B : Subgroup X} {q : ℕ}
    (hq : q.Prime) (hA : Nat.card A = q) (hB : Nat.card B = q) (hne : A ≠ B) : A ⊓ B = ⊥ := by
  have hd : Nat.card ↥(A ⊓ B) ∣ q := hA ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hq).1 hd with h1 | h1
  · exact Subgroup.card_eq_one.1 h1
  · exfalso
    apply hne
    have e1 : A ⊓ B = A := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h1, hA])
    have e2 : A ⊓ B = B := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h1, hB])
    exact e1.symm.trans e2

theorem inf_eq_bot_of_card_prime' {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {L N : Subgroup G} (hL : Nat.card L = p) (hN : Nat.card N = p) (hLN : L ≠ N) :
    L ⊓ N = ⊥ := by
  have hd : Nat.card ↥(L ⊓ N) ∣ p := hL ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · exact Subgroup.card_eq_one.mp h1
  · exfalso
    have e1 : L ⊓ N = L := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h1, hL])
    have e2 : L ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h1, hN])
    exact hLN (e1.symm.trans e2)

theorem inf_eq_bot_of_pGroup {p : ℕ} (hp : p.Prime) {H : Type*} [Group H] [Finite H]
    {E Y : Subgroup H} (k : ℕ) (hk : Nat.card E = p ^ k) (hY : ¬ p ∣ Nat.card ↥Y) : E ⊓ Y = ⊥ := by
  have hd1 : Nat.card ↥(E ⊓ Y) ∣ p ^ k := hk ▸ Subgroup.card_dvd_of_le inf_le_left
  have hd2 : Nat.card ↥(E ⊓ Y) ∣ Nat.card ↥Y :=
    Subgroup.card_dvd_of_le inf_le_right
  have hcop : Nat.Coprime (Nat.card ↥(E ⊓ Y)) p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hY (h.trans hd2))).symm
  exact Subgroup.eq_bot_of_card_eq _
    (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k hcop) hd1)

theorem isConj_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : ∀ a b : Y, orderOf a = 2 → orderOf b = 2 → IsConj a b) {x y : X} (hx : orderOf x = 2)
    (hy : orderOf y = 2) : IsConj x y := by
  have h' := h (e x) (e y) ((MulEquiv.orderOf_eq e x).trans hx)
    ((MulEquiv.orderOf_eq e y).trans hy)
  simpa using e.symm.toMonoidHom.map_isConj h'

theorem isConj_of_odd_orderOf_mul {G : Type*} [Group G] {u w : G} (hu : u * u = 1)
    (hw : w * w = 1) (hodd : Odd (orderOf (u * w))) : IsConj u w := by
  obtain ⟨k, hk⟩ := hodd
  set z := u * w with hz
  have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_left hu
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_left hw
  have hinv : u * z * u⁻¹ = z⁻¹ := by
    rw [hz, huinv, mul_inv_rev, hwinv, huinv, ← mul_assoc, hu, one_mul]
  have hpow : ∀ j : ℕ, u * z ^ j = (z ^ j)⁻¹ * u := by
    intro j
    have h := congrArg (· ^ j) hinv
    simp only [conj_pow, inv_pow] at h
    calc u * z ^ j = (u * z ^ j * u⁻¹) * u := by group
      _ = (z ^ j)⁻¹ * u := by rw [h]
  have hzm : z ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one z
  refine isConj_iff.mpr ⟨(z ^ (k + 1))⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, hpow (k + 1), ← mul_assoc, ← mul_inv_rev, ← pow_add]
  have h2 : z ^ (k + 1 + (k + 1)) = z := by
    rw [show k + 1 + (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, hzm, one_mul]
  rw [h2, hz, mul_inv_rev, hwinv, huinv, mul_assoc, hu, mul_one]

theorem isCyclic_centralizer_of_injective_hom_gen {G H : Type*} [Group G] [Group H] (Λ : G →* H)
    (hΛ : Function.Injective Λ) {p : ℕ}
    (hH : ∀ x : H, orderOf x = p → IsCyclic ↥(Subgroup.centralizer ({x} : Set H))) {g : G}
    (hg : orderOf g = p) : IsCyclic ↥(Subgroup.centralizer ({g} : Set G)) := by
  have hc := hH (Λ g) (by rw [orderOf_injective Λ hΛ g, hg])
  let φ : ↥(Subgroup.centralizer ({g} : Set G)) →*
      ↥(Subgroup.centralizer ({Λ g} : Set H)) :=
    (Λ.comp (Subgroup.centralizer ({g} : Set G)).subtype).codRestrict _ (by
      rintro ⟨x, hx⟩
      rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact hx.map Λ)
  refine isCyclic_of_injective φ ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  exact hΛ (congrArg Subtype.val h)

theorem isMulCommutative_of_card_dvd_sq {Q : Type} [Group Q] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q ∣ p ^ 2) : IsMulCommutative Q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hkQ⟩ := (Nat.dvd_prime_pow hp).mp hQ
  interval_cases k
  · have : IsCyclic Q := isCyclic_of_card_dvd_prime (p := p) (by rw [hkQ]; simp)
    infer_instance
  · have : IsCyclic Q := isCyclic_of_card_dvd_prime (p := p) (by rw [hkQ]; simp)
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hkQ

theorem leviBlock_eq_one_of_mem_center {H : Type} [Group H] (c : Subgroup H) {p : ℕ}
    (hp : p.Prime) (hc : ¬ p ∣ Nat.card c) {h : H} (hh : h ∈ c) (hpow : h ^ p = 1) : h = 1 := by
  have hpow' : (⟨h, hh⟩ : c) ^ p = 1 := Subtype.ext (by simpa using hpow)
  rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hpow') with h1 | h1
  · exact congrArg Subtype.val (orderOf_eq_one_iff.1 h1)
  · exfalso
    apply hc
    have h3 := orderOf_dvd_natCard (⟨h, hh⟩ : c)
    rwa [h1] at h3

open scoped commutatorElement in
open Subgroup in
theorem map_closure_odd_le {C : Type*} [Group C] (α : MulAut C) (x : C) :
    (closure {c | c * x = x * c ∧ Odd (orderOf c)}).map α.toMonoidHom ≤
      closure {c | c * α x = α x * c ∧ Odd (orderOf c)} := by
  rw [MonoidHom.map_closure]
  refine closure_mono ?_
  rintro _ ⟨c, ⟨hc, hodd⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, hc, map_mul]
  · simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.orderOf_eq] using hodd

theorem mem_normalizer_zpowers_iff_of_order_three {X : Type*} [Group X] {σ g : X}
    (hσ : orderOf σ = 3) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers σ : Set X) ↔
      g * σ * g⁻¹ = σ ∨ g * σ * g⁻¹ = σ⁻¹ := by
  constructor
  · intro hg
    have h1 : g * σ * g⁻¹ ∈ Subgroup.zpowers σ :=
      (Subgroup.mem_normalizer_iff.mp hg σ).mp (Subgroup.mem_zpowers σ)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h1
    rw [← zpow_mod_orderOf, hσ] at hj
    have hj3 : j % ((3 : ℕ) : ℤ) = 0 ∨ j % ((3 : ℕ) : ℤ) = 1 ∨ j % ((3 : ℕ) : ℤ) = 2 := by omega
    rcases hj3 with h | h | h
    · exfalso
      rw [h, zpow_zero] at hj
      rw [conj_eq_one_iff.mp hj.symm, orderOf_one] at hσ
      norm_num at hσ
    · left
      rw [h, zpow_one] at hj
      exact hj.symm
    · right
      rw [h] at hj
      have h3 : σ ^ 3 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one σ
      have e : σ ^ ((2 : ℕ) : ℤ) = σ⁻¹ := by
        rw [zpow_natCast, eq_inv_iff_mul_eq_one, ← pow_succ, h3]
      rw [← e]
      exact hj.symm
  · intro h
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    simp only [MonoidHom.coe_ofClass, MulAut.conj_apply]
    rcases h with h | h
    · rw [h]
    · rw [h, Subgroup.zpowers_inv]

theorem mem_of_index_le_two {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N.index ≤ 2) {x : G} (hx : Odd (orderOf x)) : x ∈ N := by
  have hi0 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  set y : G ⧸ N := QuotientGroup.mk x with hy
  have h1 : orderOf y ∣ orderOf x := orderOf_map_dvd (QuotientGroup.mk' N) x
  have h2 : orderOf y ∣ N.index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard y
  have hodd : Odd (orderOf y) := Odd.of_dvd_nat hx h1
  have hy1 : orderOf y = 1 := by
    have hle : orderOf y ≤ 2 := (Nat.le_of_dvd (by omega) h2).trans hN
    rcases Nat.lt_or_ge (orderOf y) 2 with h | h
    · have : 0 < orderOf y := hodd.pos
      omega
    · have : orderOf y = 2 := le_antisymm hle h
      rw [this] at hodd
      exact absurd hodd (by decide)
  have : y = 1 := orderOf_eq_one_iff.1 hy1
  exact (QuotientGroup.eq_one_iff x).1 this

open Subgroup in
theorem mem_of_isSubnormal_of_orderOf_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : ¬ p ^ 2 ∣ Nat.card G) {L : Subgroup G} (hL : L.IsSubnormal)
    (hpL : p ∣ Nat.card L) {x : G} (hx : orderOf x = p) : x ∈ L := by
  induction hL with
  | top => exact mem_top x
  | step H K h_le hK hN ih =>
    have hxK : x ∈ K := ih (hpL.trans (card_dvd_of_le h_le))
    have : (H.subgroupOf K).Normal := hN
    let q := QuotientGroup.mk' (H.subgroupOf K)
    have h1 : q ⟨x, hxK⟩ ^ p = 1 := by
      rw [← map_pow]
      have : (⟨x, hxK⟩ : K) ^ p = 1 := Subtype.ext (by rw [← hx]; exact pow_orderOf_eq_one x)
      rw [this, map_one]
    have h2 : q ⟨x, hxK⟩ ^ Nat.card (K ⧸ H.subgroupOf K) = 1 := pow_card_eq_one'
    have hcop : Nat.Coprime p (Nat.card (K ⧸ H.subgroupOf K)) := by
      rw [Nat.coprime_comm, ← index_eq_card]
      refine (Nat.Coprime.symm ?_)
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      apply hG
      have hK' : Nat.card K = (H.subgroupOf K).index * Nat.card H := by
        rw [← Nat.card_congr (subgroupOfEquivOfLe h_le).toEquiv, index_mul_card]
      have : p ^ 2 ∣ Nat.card K := by
        rw [hK', pow_two]
        exact Nat.mul_dvd_mul hdvd hpL
      exact this.trans (card_subgroup_dvd_card K)
    have h3 : q ⟨x, hxK⟩ = 1 := by
      have := pow_gcd_eq_one.2 ⟨h1, h2⟩
      rwa [hcop, pow_one] at this
    have h4 : (⟨x, hxK⟩ : K) ∈ H.subgroupOf K := (QuotientGroup.eq_one_iff _).1 h3
    exact h4

theorem mem_of_odd_of_index_le_two {X : Type} [Group X] [Finite X] {N : Subgroup X}
    (hidx : N.index ≤ 2) {x : X} (hx : Odd (orderOf x)) : x ∈ N := by
  have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hsq : x ^ 2 ∈ N := by
    rcases (by omega : N.index = 1 ∨ N.index = 2) with h1 | h2
    · rw [Subgroup.index_eq_one.1 h1]
      exact Subgroup.mem_top _
    · have := Subgroup.normal_of_index_eq_two h2
      have := Subgroup.pow_index_mem N x
      rwa [h2] at this
  obtain ⟨m, hm⟩ := hx
  have : x = (x ^ 2) ^ (m + 1) := by
    rw [← pow_mul]
    calc x = x ^ (orderOf x) * x := by rw [pow_orderOf_eq_one, one_mul]
      _ = x ^ (2 * (m + 1)) := by rw [← pow_succ, hm]; ring_nf
  rw [this]
  exact Subgroup.pow_mem _ hsq m.succ

theorem mem_of_odd_of_index_two {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2)
    {g : G} (hg : Odd (orderOf g)) : g ∈ H := by
  obtain ⟨m, hm⟩ := hg
  have h : (g ^ (m + 1)) ^ 2 = g := by
    rw [← pow_mul, show (m + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  exact h ▸ Subgroup.sq_mem_of_index_two hH _

theorem mem_of_odd_of_relIndex_eq_two {G : Type*} [Group G] {N H : Subgroup G}
    (hidx : N.relIndex H = 2) {g : G} (hg : g ∈ H) (hodd : Odd (orderOf g)) : g ∈ N := by
  have hN : (N.subgroupOf H).index = 2 := hidx
  have : (N.subgroupOf H).Normal := Subgroup.normal_of_index_eq_two hN
  set x : ↥H := ⟨g, hg⟩ with hx
  have h2 : x ^ 2 ∈ N.subgroupOf H := by
    have := Subgroup.pow_index_mem (N.subgroupOf H) x
    rwa [hN] at this
  obtain ⟨k, hk⟩ := hodd
  have hord : orderOf x = 2 * k + 1 := by
    rw [hx, Subgroup.orderOf_mk]
    exact hk
  have : x = (x ^ 2) ^ (k + 1) := by
    have e : (x ^ 2) ^ (k + 1) = x ^ (2 * k + 1) * x := by
      rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
    rw [e, ← hord, pow_orderOf_eq_one, one_mul]
  have : x ∈ N.subgroupOf H := by
    rw [this]
    exact pow_mem h2 _
  exact Subgroup.mem_subgroupOf.mp this

theorem mem_of_two_pow_mem {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hx : orderOf x = 3) {k : ℕ} (hk : x ^ 2 ^ k ∈ H) : x ∈ H := by
  have hmod : (2 ^ k * 2 ^ k) % 3 = 1 := by
    rw [← mul_pow, Nat.pow_mod]
    norm_num
  have h2 := pow_mod_orderOf x (2 ^ k * 2 ^ k)
  rw [hx, hmod, pow_one] at h2
  rw [h2.trans (pow_mul x _ _)]
  exact H.pow_mem hk _

open Subgroup in
theorem mem_zpowers_cases_four {G : Type*} [Group G] {c g : G} (hc : orderOf c = 4)
    (hg : g ∈ zpowers c) : g = 1 ∨ g = c ∨ g = c ^ 2 ∨ g = c ^ 3 := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
  rw [← zpow_mod_orderOf, hc]
  have h0 : 0 ≤ k % ((4 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have h4 : k % ((4 : ℕ) : ℤ) < 4 := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k % ((4 : ℕ) : ℤ) = m := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  rw [hm] at h4 ⊢
  have hm4 : m < 4 := by omega
  interval_cases m <;> simp

open scoped commutatorElement in
open Subgroup in
theorem mem_zpowers_iff_of_order {Y : Type} [Group Y] {a x : Y} (ha : orderOf a = 2) :
    x ∈ zpowers a ↔ x = 1 ∨ x = a := by
  classical
  have hfin : IsOfFinOrder a := orderOf_pos_iff.1 (by rw [ha]; norm_num)
  rw [hfin.mem_zpowers_iff_mem_range_orderOf, ha]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact Or.inl (pow_zero a)
    · exact Or.inr (pow_one a)
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, pow_zero a⟩
    · exact ⟨1, by norm_num, pow_one x⟩

open Equiv in
theorem mem_zpowers_of_commute {c σ : Perm (Fin 7)} (hc : orderOf c = 7) (hσ : Commute σ c) :
    σ ∈ Subgroup.zpowers c := by
  classical
  have hcyc : c.IsCycle := Perm.isCycle_of_prime_order' (by rw [hc]; norm_num)
    (by rw [hc, Fintype.card_fin]; norm_num)
  have hsupp : c.supportFinset = Finset.univ := by
    have h := hcyc.orderOf
    rw [hc] at h
    exact Finset.eq_univ_of_card _ (by rw [← h, Fintype.card_fin])
  obtain ⟨hc', hmem⟩ := hcyc.commute_iff.1 hσ
  have h1 : Perm.ofSubtype (σ.subtypePerm hc') = σ :=
    Perm.ofSubtype_subtypePerm hc' fun x _ => by rw [hsupp]; exact Finset.mem_univ x
  rwa [h1] at hmem

theorem mem_zpowers_of_orderOf_eq_prime {M : Type*} [Group M] {p : ℕ} [Fact p.Prime]
    {d x : M} (hd : orderOf d = p) (hx : x ∈ Subgroup.zpowers d) (hx1 : x ≠ 1) :
    d ∈ Subgroup.zpowers x := by
  have hp := (Fact.out : p.Prime)
  have hfin : (Subgroup.zpowers d : Set M).Finite := by
    have : IsOfFinOrder d := orderOf_pos_iff.mp (hd ▸ hp.pos)
    exact this.finite_zpowers
  have : Finite (Subgroup.zpowers d) := hfin.to_subtype
  have hle : Subgroup.zpowers x ≤ Subgroup.zpowers d := Subgroup.zpowers_le.mpr hx
  have hcx : Nat.card (Subgroup.zpowers x) ∣ p := by
    rw [← hd, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hle
  have hcx1 : Nat.card (Subgroup.zpowers x) ≠ 1 := by
    rw [Nat.card_zpowers]
    intro h1
    exact hx1 (orderOf_eq_one_iff.mp h1)
  have hcx' : Nat.card (Subgroup.zpowers x) = p := by
    rcases (Nat.dvd_prime hp).mp hcx with h | h
    · exact absurd h hcx1
    · exact h
  have heq : Subgroup.zpowers x = Subgroup.zpowers d :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hcx', Nat.card_zpowers, hd])
  rw [heq]
  exact Subgroup.mem_zpowers d

theorem mem_zpowers_of_orderOf_three {K : Type*} [Group K] {f x : K}
    (hf3 : orderOf f = 3) (hx : x ∈ Subgroup.zpowers f) :
    x = 1 ∨ x = f ∨ x = f ^ 2 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_mod_orderOf, hf3]
  have hr : k % ((3 : ℕ) : ℤ) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨
      k % ((3 : ℕ) : ℤ) = 2 := by omega
  rcases hr with h | h | h <;> rw [h]
  · exact Or.inl (zpow_zero f)
  · exact Or.inr (Or.inl (zpow_one f))
  · exact Or.inr (Or.inr (zpow_ofNat f 2))

theorem mem_zpowers_of_pow_eq_one {Γ : Type*} [Group Γ] [Finite Γ] [IsCyclic Γ] {p : ℕ}
    (hp : 0 < p) {σ τ : Γ} (hσ : orderOf σ = p) (hτ : τ ^ p = 1) : τ ∈ Subgroup.zpowers σ := by
  classical
  have := Fintype.ofFinite Γ
  by_contra hτσ
  have h1 := IsCyclic.card_pow_eq_one_le (α := Γ) hp
  have hsub : insert τ (Subgroup.zpowers σ : Set Γ).toFinset ⊆
      Finset.univ.filter (fun a : Γ => a ^ p = 1) := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rcases ha with rfl | ha
    · exact hτ
    · rw [Set.mem_toFinset] at ha
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ← hσ,
        pow_orderOf_eq_one, _root_.one_zpow]
  have hcard := Finset.card_le_card hsub
  have hzc : (Subgroup.zpowers σ : Set Γ).toFinset.card = p := by
    rw [← Nat.card_eq_card_toFinset]
    exact (Nat.card_zpowers σ).trans hσ
  rw [Finset.card_insert_of_notMem (by rwa [Set.mem_toFinset]), hzc] at hcard
  omega

theorem mem_zpowers_of_pow_eq_one_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] {p : ℕ}
    (hp : p.Prime) {σ τ : G} (hσ : orderOf σ = p) (hτ : τ ^ p = 1) :
    τ ∈ Subgroup.zpowers σ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set S : Finset G := Finset.univ.filter fun a => a ^ p = 1 with hS
  have hcardS : S.card ≤ p := IsCyclic.card_pow_eq_one_le (α := G) hp.pos
  set Z : Finset G := (Subgroup.zpowers σ : Set G).toFinset with hZ
  have hZS : Z ⊆ S := by
    intro a ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (by simpa [hZ] using ha)
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ← hσ,
      pow_orderOf_eq_one, _root_.one_zpow]
  have hZcard : Z.card = p := by
    have h1 : Nat.card (Subgroup.zpowers σ) = p := by rw [Nat.card_zpowers, hσ]
    rw [hZ, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact h1
  have hZeq : Z = S := Finset.eq_of_subset_of_card_le hZS (by rw [hZcard]; exact hcardS)
  have hτS : τ ∈ S := by simp [hS, hτ]
  rw [← hZeq] at hτS
  simpa [hZ] using hτS

theorem mem_zpowers_of_pow_orderOf_eq_one {A : Type*} [Group A] [Finite A] [IsCyclic A]
    {c a : A} (h : a ^ orderOf c = 1) : a ∈ Subgroup.zpowers c := by
  have hle : Subgroup.zpowers a ≤ Subgroup.zpowers c := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one h
  exact hle (Subgroup.mem_zpowers a)

theorem mem_zpowers_of_pow_three_of_isCyclic {T : Type*} [Group T] [Finite T] [IsCyclic T]
    {a b : T} (ha : orderOf a = 3) (hb : b ^ 3 = 1) : b ∈ Subgroup.zpowers a := by
  classical
  have := Fintype.ofFinite T
  by_contra hnb
  have hS := IsCyclic.card_pow_eq_one_le (α := T) (n := 3) (by norm_num)
  have ha3 : a ^ 3 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hzp : ∀ x ∈ Subgroup.zpowers a, x ^ 3 = 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha3, one_zpow]
  have hsub : insert b (Finset.univ.filter fun x : T => x ∈ Subgroup.zpowers a) ⊆
      Finset.univ.filter fun x : T => x ^ 3 = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hx
    · exact hb
    · exact hzp x hx
  have hcard3 : (Finset.univ.filter fun x : T => x ∈ Subgroup.zpowers a).card = 3 := by
    have h3 : Nat.card (Subgroup.zpowers a) = 3 := by rw [Nat.card_zpowers, ha]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h3
    exact h3
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hnb), hcard3] at h4
  omega

theorem mem_zpowers_zpow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {a : G}
    (hap : a ^ p = 1) {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) : a ∈ Subgroup.zpowers (a ^ s) := by
  have hcop : IsCoprime s (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime s.natAbs p := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact hs (Int.natCast_dvd.mpr h)
    exact this
  obtain ⟨x, y, hxy⟩ := hcop
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨x, ?_⟩
  rw [← zpow_mul]
  have h1 : s * x = 1 - y * p := by linarith
  rw [h1, zpow_sub, zpow_one, mul_comm y, zpow_mul, zpow_natCast, hap, one_zpow, inv_one,
    mul_one]

theorem mulAut_eq_one_of_card_lt_of_pow_eq_one {Q : Type*} [Group Q] [Finite Q] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q < p) (α : MulAut Q) (hα : α ^ p = 1) : α = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hA : IsPGroup p (Subgroup.zpowers α) := by
    intro g
    refine ⟨1, ?_⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.2
    apply Subtype.ext
    simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hα, one_zpow]
  have h1 : Nat.card Q ≡ Nat.card (MulAction.fixedPoints (Subgroup.zpowers α) Q) [MOD p] :=
    hA.card_modEq_card_fixedPoints Q
  have hFle : Nat.card (MulAction.fixedPoints (Subgroup.zpowers α) Q) ≤ Nat.card Q :=
    Finite.card_subtype_le (fun x => x ∈ MulAction.fixedPoints (Subgroup.zpowers α) Q)
  have hFlt : Nat.card (MulAction.fixedPoints (Subgroup.zpowers α) Q) < p :=
    lt_of_le_of_lt hFle hQ
  have hcard : Nat.card (MulAction.fixedPoints (Subgroup.zpowers α) Q) = Nat.card Q :=
    (h1.eq_of_lt_of_lt hQ hFlt).symm
  have hall : MulAction.fixedPoints (Subgroup.zpowers α) Q = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (le_of_eq ?_)
    rw [Set.ncard_univ, ← Nat.card_coe_set_eq, hcard]
  refine MulEquiv.ext (fun s => ?_)
  have hs : s ∈ MulAction.fixedPoints (Subgroup.zpowers α) Q := by
    rw [hall]
    exact Set.mem_univ s
  have hfix : α s = s := (MulAction.mem_fixedPoints.mp hs) ⟨α, Subgroup.mem_zpowers α⟩
  rw [MulAut.one_apply]
  exact hfix

open Subgroup in
theorem mul_comm_of_mem_closure_odd_e8 {G : Type*} [Group G] {t x : G}
    (hx : x ∈ closure {c : G | c * t = t * c ∧ Odd (orderOf c)}) : x * t = t * x := by
  have hle : closure {c : G | c * t = t * c ∧ Odd (orderOf c)} ≤ centralizer {t} :=
    (closure_le _).2 fun c hc => mem_centralizer_singleton_iff.2 hc.1
  exact mem_centralizer_singleton_iff.1 (hle hx)

theorem mul_pow_orderOf_eq_of_sq_eq_one {X : Type*} [Group X] {t a : X} (ht : t ^ 2 = 1)
    (hta : Commute t a) (hd : Odd (orderOf a)) : (t * a) ^ orderOf a = t := by
  rw [hta.mul_pow, pow_orderOf_eq_one, mul_one]
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_succ, pow_mul, ht, one_pow, one_mul]

theorem ne_inv_of_orderOf_eq_three {G : Type*} [Group G] {y : G} (hy : orderOf y = 3) :
    y ≠ y⁻¹ := by
  intro h
  have h2 : y ^ 2 = 1 := by
    rw [pow_two]
    calc y * y = y * y⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel y
  have := orderOf_dvd_of_pow_eq_one h2
  rw [hy] at this
  exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)

theorem ne_one_of_orderOf_three {G : Type} [Group G] {t : G} (h : orderOf t = 3) : t ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at h
  exact absurd h (by norm_num)

open Subgroup in
theorem normalizer_zpowers_eq {H : Type} [Group H] {u : H} (hu : orderOf u = 2) :
    normalizer ((zpowers u : Subgroup H) : Set H) = centralizer ({u} : Set H) := by
  ext n
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro hn
    have h1 : n * u * n⁻¹ ∈ zpowers u := ((mem_normalizer_iff.1 hn) u).1 (mem_zpowers u)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h1
    have hmod : u ^ k = u ^ (k % 2) := by
      have h := zpow_mod_orderOf u k
      rw [hu] at h
      simpa using h.symm
    have hcase : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hu1 : u ≠ 1 := fun h => by rw [h, orderOf_one] at hu; omega
    rcases hcase with h0 | h1'
    · rw [hmod, h0, zpow_zero] at hk
      exfalso
      apply hu1
      have : n * u * n⁻¹ = 1 := hk.symm
      simpa using this
    · rw [hmod, h1', zpow_one] at hk
      calc n * u = n * u * n⁻¹ * n := by group
        _ = u * n := by rw [← hk]
  · intro hn
    refine Subgroup.centralizer_le_normalizer (zpowers u : Set H) ?_
    rw [mem_centralizer_iff]
    intro g hg
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hg
    exact (Commute.zpow_right (show Commute n u from hn) m).eq.symm

open Subgroup in
theorem normalizer_zpowers_eq_centralizer {X : Type*} [Group X] {x : X}
    (hx : orderOf x = 2) : normalizer (zpowers x : Set X) = centralizer ({x} : Set X) := by
  ext g
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro hg
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 ((mem_normalizer_iff.1 hg x).1 (mem_zpowers x))
    rw [← zpow_mod_orderOf, hx] at hk
    rcases Int.emod_two_eq k with h0 | h1
    · exfalso
      rw [Nat.cast_ofNat, h0, zpow_zero] at hk
      have h1 : x = 1 := by
        have := congrArg (fun y => g⁻¹ * y * g) hk
        simpa [mul_assoc] using this.symm
      rw [h1, orderOf_one] at hx
      exact absurd hx (by norm_num)
    · rw [Nat.cast_ofNat, h1, zpow_one] at hk
      calc g * x = (g * x * g⁻¹) * g := by group
        _ = x * g := by rw [← hk]
  · intro hg
    have hc : ∀ n : ℤ, g * x ^ n * g⁻¹ = x ^ n := fun n => by
      rw [(Commute.zpow_right (show Commute g x from hg) n).eq, mul_inv_cancel_right]
    rw [mem_normalizer_iff]
    intro h
    simp only [mem_zpowers_iff]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, (hc n).symm⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h' : g * h * g⁻¹ = g * x ^ n * g⁻¹ := by rw [hc n, hn]
      simpa using h'.symm

theorem not_elemAbelian_of_le_cyclic {A : Type*} [Group A] {p : ℕ} (hp : p.Prime)
    (R E : Subgroup A) [Finite R] [IsCyclic R] (hER : E ≤ R) (hEp : ∀ x ∈ E, x ^ p = 1)
    (hcard : Nat.card E = p ^ 4) : False := by
  classical
  have : Fintype R := Fintype.ofFinite R
  have hle : Nat.card E ≤ Nat.card {a : R // a ^ p = 1} := by
    refine Nat.card_le_card_of_injective
      (fun a : E => (⟨⟨a.1, hER a.2⟩, Subtype.ext (hEp a.1 a.2)⟩ : {a : R // a ^ p = 1})) ?_
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun t : {a : R // a ^ p = 1} => ((t.1 : R) : A)) hab
  have h2 : Nat.card {a : R // a ^ p = 1} ≤ p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le hp.pos
  rw [hcard] at hle
  have : p ^ 1 < p ^ 4 := Nat.pow_lt_pow_right hp.one_lt (by norm_num)
  rw [pow_one] at this
  omega

theorem not_isCyclic_of_exponent_sq {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hpow : ∀ u : P, u ^ p = 1) (hcard : Nat.card P = p ^ 2) : ¬ IsCyclic P := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have h1 : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hpow g)
  rw [hg, hcard] at h1
  have h2 : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h1
  have h3 := hp.two_le
  nlinarith

theorem not_three_dvd_card_center {G : Type} [Group G] [Finite G]
    (h : ∀ w ∈ Subgroup.center G, ¬ 3 ∣ orderOf w) : ¬ 3 ∣ Nat.card (Subgroup.center G) := by
  intro h3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) 3 h3
  apply h (x : G) x.2
  rw [Subgroup.orderOf_coe, hx]

theorem not_two_dvd_of_odd {G : Type*} [Group G] {M : Subgroup G}
    (hodd : Odd (Nat.card M)) {x : G} (hx : x ∈ M) (h2 : orderOf x = 2) : False := by
  have h := Subgroup.orderOf_dvd_natCard M hx
  rw [h2] at h
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)

theorem oddInner_transport {S X : Type} [Group S] [Group X] (e : S ≃* X)
    (hX : ∀ ψ : MulAut X, Odd (orderOf ψ) → ∃ x : X, ψ = MulAut.conj x) :
    ∀ φ : MulAut S, Odd (orderOf φ) → ∃ g : S, φ = MulAut.conj g := by
  intro φ hφ
  have hψ : Odd (orderOf (MulAut.congr e φ)) := by
    rw [MulEquiv.orderOf_eq]
    exact hφ
  obtain ⟨x, hx⟩ := hX _ hψ
  refine ⟨e.symm x, MulEquiv.ext fun s => ?_⟩
  apply e.injective
  have h1 := congrArg (fun ψ : MulAut X => ψ (e s)) hx
  simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulAut.conj_apply] at h1
  simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact h1

theorem odd_card {K : Type} {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hK : Nat.card K = p ^ f) :
    Odd (Nat.card K) := by
  rw [hK]
  exact (hp.eq_two_or_odd'.resolve_left hp2).pow

theorem odd_card_of_forall_odd_orderOf {H : Type*} [Group H] [Finite H] (h : ∀ x : H, Odd (orderOf x)) :
    Odd (Nat.card H) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 h2
  have := h x
  rw [hx] at this
  exact absurd this (by decide)

theorem odd_mem_of_card_eq_two_mul {G : Type*} [Group G] [Finite G] {H M : Subgroup G}
    (hHM : H ≤ M) (hcard : Nat.card M = 2 * Nat.card H) {x : G} (hx : x ∈ M)
    (hodd : Odd (orderOf x)) : x ∈ H := by
  set H' := H.subgroupOf M with hH'
  have hcH' : Nat.card H' = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv
  have hidx : H'.index = 2 := by
    have h1 := Subgroup.card_mul_index H'
    rw [hcH', hcard] at h1
    have hpos : 0 < Nat.card H := Nat.card_pos
    nlinarith
  have hsq := Subgroup.sq_mem_of_index_two hidx ⟨x, hx⟩
  have hsq' : x ^ 2 ∈ H := by
    rw [hH', Subgroup.mem_subgroupOf] at hsq
    simpa using hsq
  obtain ⟨t, ht⟩ := hodd
  have hx1 : x = (x ^ 2) ^ (t + 1) := by
    rw [← pow_mul, show 2 * (t + 1) = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  rw [hx1]
  exact Subgroup.pow_mem _ hsq' _

theorem odd_orderOf_of_cube {G : Type*} [Group G] {x : G} (h : x * x * x = 1) : Odd (orderOf x) :=
  Odd.of_dvd_nat (by decide : Odd 3)
    (orderOf_dvd_of_pow_eq_one (by simpa [pow_succ, mul_assoc] using h))

theorem odd_orderOf_of_pow_three {G : Type*} [Group G] {g : G} (h : g ^ 3 = 1) :
    Odd (orderOf g) :=
  Odd.of_dvd_nat (by decide) (orderOf_dvd_of_pow_eq_one h)

theorem orderOf_conj_inv {X : Type*} [Group X] (g x : X) : orderOf (g⁻¹ * x * g) = orderOf x := by
  rw [show g⁻¹ * x * g = MulAut.conj g⁻¹ x by simp, MulEquiv.orderOf_eq]

theorem orderOf_conj_pair {G : Type*} [Group G] (g a b : G) :
    orderOf (g * a * g⁻¹ * (g * b * g⁻¹)) = orderOf (a * b) := by
  rw [show g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ by group]
  exact (SemiconjBy.orderOf_eq g (by simp [SemiconjBy, mul_assoc])).symm

theorem orderOf_cycle4 :
    orderOf (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun k hk hk0 => ?_⟩
  interval_cases k <;> decide

theorem orderOf_cycle_three : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem orderOf_dvd_card_of_mem {α : Type*} [Group α] {A : Subgroup α} {a : α} (ha : a ∈ A) :
    orderOf a ∣ Nat.card A := by
  have := orderOf_dvd_natCard (⟨a, ha⟩ : A)
  rwa [Subgroup.orderOf_mk] at this

theorem orderOf_dvd_four_hundred_twenty (σ : Equiv.Perm (Fin 7)) : orderOf σ ∣ 420 := by
  rw [← Equiv.Perm.lcm_cycleType]
  refine Multiset.lcm_dvd.mpr fun n hn => ?_
  have h1 := Equiv.Perm.le_card_supportFinset_of_mem_cycleType hn
  have h2 := Equiv.Perm.two_le_of_mem_cycleType hn
  have h3 : σ.supportFinset.card ≤ 7 := by
    simpa using Finset.card_le_univ σ.supportFinset
  have h7 : n ≤ 7 := h1.trans h3
  interval_cases n <;> norm_num

theorem orderOf_eq_eight_of {G : Type*} [Group G] {x : G} (h4 : x ^ 4 ≠ 1) (h8 : x ^ 8 = 1) :
    orderOf x = 8 := by
  have hd : orderOf x ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one h8
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have : j = 3 := by
    by_contra hne
    have hj3 : j ≤ 2 := by omega
    apply h4
    have : orderOf x ∣ 4 := by
      rw [hj']
      calc 2 ^ j ∣ 2 ^ 2 := pow_dvd_pow 2 hj3
        _ = 4 := by norm_num
    exact orderOf_dvd_iff_pow_eq_one.mp this
  rw [hj', this]
  norm_num

theorem orderOf_eq_one_of_dvd_sub_one {p q : ℕ} (hq : 1 ≤ q) (h : p ∣ q - 1) :
    orderOf ((q : ℕ) : ZMod p) = 1 := by
  rw [orderOf_eq_one_iff]
  have := (ZMod.natCast_eq_zero_iff (q - 1) p).2 h
  rw [Nat.cast_sub hq, Nat.cast_one, sub_eq_zero] at this
  exact this

theorem orderOf_eq_six {X : Type*} [Group X] {u : X} (h6 : u ^ 6 = 1) (h2 : u ^ 2 ≠ 1)
    (h3 : u ^ 3 ≠ 1) : orderOf u = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime h6 fun p hp hpd => ?_
  have h6' : p ∣ 2 * 3 := hpd
  rcases (Nat.Prime.dvd_mul hp).1 h6' with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
    simpa using h3
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    simpa using h2

theorem orderOf_eq_three {K : Type*} [Group K] {g : K} (hg : g ^ 3 = 1) (hg1 : g ≠ 1) :
    orderOf g = 3 :=
  orderOf_eq_prime hg hg1

theorem orderOf_eq_two' {X : Type*} [Group X] {g : X} (h2 : g * g = 1) (h1 : g ≠ 1) :
    orderOf g = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [pow_two, h2]) h1

theorem orderOf_eq_two_iff' {G : Type*} [Group G] (x : G) : orderOf x = 2 ↔ x ≠ 1 ∧ x * x = 1 := by
  rw [orderOf_eq_prime_iff, pow_two, and_comm]

theorem orderOf_gen_eq_four {X : Type} [Group X] {U : Subgroup X} {s : U}
    (hs : ∀ x : U, x ∈ Subgroup.zpowers s) (hU4 : Nat.card U = 4) : orderOf (s : X) = 4 := by
  rw [Subgroup.orderOf_coe, ← hU4, orderOf_eq_card_of_forall_mem_zpowers hs]

theorem orderOf_mul_comm' {X : Type*} [Group X] (s t : X) : orderOf (t * s) = orderOf (s * t) := by
  have h : MulAut.conj s⁻¹ (s * t) = t * s := by
    rw [MulAut.conj_apply]
    group
  rw [← h, MulEquiv.orderOf_eq]

theorem orderOf_natCast_eq_two_of_dvd_add_one {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ q + 1) : orderOf ((q : ℕ) : ZMod p) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((q + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  have hq : (q : ZMod p) = -1 := by
    rw [Nat.cast_add, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h1
    have : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 this))
  rw [hq]
  exact orderOf_eq_prime (by norm_num) hne

theorem orderOf_natCast_pos {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    0 < orderOf (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hq : (q : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hq⟩)

theorem orderOf_ne_fifteen (σ : Equiv.Perm (Fin 7)) : orderOf σ ≠ 15 := by
  intro h
  have hlcm := σ.lcm_cycleType
  have hsum : σ.cycleType.sum ≤ 7 := by
    rw [σ.sum_cycleType]
    simpa using Finset.card_le_univ σ.supportFinset
  have hmem : ∀ c ∈ σ.cycleType, c = 3 ∨ c = 5 := by
    intro c hc
    have h1 : c ∣ 15 := h ▸ σ.dvd_of_mem_cycleType hc
    have h2 : c ≤ 7 := (Multiset.le_sum_of_mem hc).trans hsum
    have h3 := σ.two_le_of_mem_cycleType hc
    interval_cases c <;> simp_all
  have h3 : 3 ∈ σ.cycleType := by
    by_contra h3
    have : σ.cycleType.lcm ∣ 5 := Multiset.lcm_dvd.mpr fun c hc => by
      rcases hmem c hc with rfl | rfl
      · exact absurd hc h3
      · exact dvd_rfl
    rw [hlcm, h] at this
    norm_num at this
  have h5 : 5 ∈ σ.cycleType := by
    by_contra h5
    have : σ.cycleType.lcm ∣ 3 := Multiset.lcm_dvd.mpr fun c hc => by
      rcases hmem c hc with rfl | rfl
      · exact dvd_rfl
      · exact absurd hc h5
    rw [hlcm, h] at this
    norm_num at this
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h3
  rw [ht] at h5 hsum
  rw [Multiset.sum_cons] at hsum
  have h5' : 5 ∈ t := (Multiset.mem_cons.mp h5).resolve_left (by norm_num)
  have := Multiset.le_sum_of_mem h5'
  omega

theorem orderOf_ne_twentyOne (σ : Equiv.Perm (Fin 9)) : orderOf σ ≠ 21 := by
  intro h
  have hl : σ.cycleType.lcm = 21 := by rw [Equiv.Perm.lcm_cycleType, h]
  have hsum : σ.cycleType.sum ≤ 9 := by
    rw [Equiv.Perm.sum_cycleType]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 9)
  have hmem : ∀ n ∈ σ.cycleType, n = 3 ∨ n = 7 := by
    intro n hn
    have h1 : n ∣ 21 := h ▸ Equiv.Perm.dvd_of_mem_cycleType hn
    have h2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
    have h3 : n ≤ 9 := (Multiset.le_sum_of_mem hn).trans hsum
    interval_cases n <;> omega
  have h7 : 7 ∈ σ.cycleType := by
    by_contra h7
    have : σ.cycleType.lcm ∣ 3 := Multiset.lcm_dvd.mpr fun n hn => by
      rcases hmem n hn with rfl | rfl
      · exact dvd_rfl
      · exact absurd hn h7
    rw [hl] at this
    norm_num at this
  have h3 : 3 ∈ σ.cycleType := by
    by_contra h3
    have : σ.cycleType.lcm ∣ 7 := Multiset.lcm_dvd.mpr fun n hn => by
      rcases hmem n hn with rfl | rfl
      · exact absurd hn h3
      · exact dvd_rfl
    rw [hl] at this
    norm_num at this
  have h3' : 3 ∈ σ.cycleType.erase 7 := (Multiset.mem_erase_of_ne (by norm_num)).mpr h3
  have he := Multiset.sum_erase h7
  have hle := Multiset.le_sum_of_mem h3'
  omega

theorem orderOf_ne_twenty_one {k : ℕ} (hk : k ≤ 9) (σ : Equiv.Perm (Fin k)) :
    orderOf σ ≠ 21 := by
  intro h
  have hl := Equiv.Perm.lcm_cycleType σ
  have hs := Equiv.Perm.sum_cycleType_le σ
  rw [Fintype.card_fin] at hs
  rw [h] at hl
  have hmem : ∀ x ∈ σ.cycleType, x = 1 ∨ x = 3 ∨ x = 7 := by
    intro x hx
    have h1 : x ∣ 21 := hl ▸ Multiset.dvd_lcm hx
    have h2 : x ≤ 9 := (Multiset.le_sum_of_mem hx).trans (hs.trans hk)
    interval_cases x <;> omega
  have h7 : 7 ∈ σ.cycleType := by
    by_contra h7
    have h3 : σ.cycleType.lcm ∣ 3 := Multiset.lcm_dvd.2 fun x hx => by
      rcases hmem x hx with rfl | rfl | rfl
      · exact one_dvd _
      · exact dvd_rfl
      · exact absurd hx h7
    rw [hl] at h3
    omega
  have h3 : 3 ∈ σ.cycleType := by
    by_contra h3
    have h4 : σ.cycleType.lcm ∣ 7 := Multiset.lcm_dvd.2 fun x hx => by
      rcases hmem x hx with rfl | rfl | rfl
      · exact one_dvd _
      · exact absurd hx h3
      · exact dvd_rfl
    rw [hl] at h4
    omega
  obtain ⟨s, hs3⟩ := Multiset.exists_cons_of_mem h3
  have h7' : 7 ∈ s := by
    have : 7 ∈ (3 ::ₘ s) := hs3 ▸ h7
    rcases Multiset.mem_cons.1 this with h | h
    · omega
    · exact h
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h7'
  have hsum : σ.cycleType.sum = 3 + (7 + t.sum) := by
    rw [hs3, ht]
    simp
  omega

theorem orderOf_perm_five_le (σ : Equiv.Perm (Fin 5)) : orderOf σ ≤ 6 := by
  have h : ∀ τ : Equiv.Perm (Fin 5), τ ^ 4 = 1 ∨ τ ^ 3 = 1 ∨ τ ^ 5 = 1 ∨ τ ^ 6 = 1 := by
    decide +kernel
  rcases h σ with h4 | h3 | h5 | h6
  · exact (Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h4)).trans (by norm_num)
  · exact (Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h3)).trans (by norm_num)
  · exact (Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h5)).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h6)

theorem orderOf_perm_four_le (σ : Equiv.Perm (Fin 4)) : orderOf σ ≤ 4 := by
  have h : ∀ τ : Equiv.Perm (Fin 4), τ ^ 4 = 1 ∨ τ ^ 3 = 1 := by decide +kernel
  rcases h σ with h4 | h3
  · exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h4)
  · exact (Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h3)).trans (by norm_num)

open Equiv in
theorem orderOf_swap_zero_one : orderOf (Equiv.swap (0 : Fin 8) 1) = 2 :=
  Perm.IsSwap.orderOf (Perm.swap_isSwap_iff.mpr (by decide))

theorem orderOf_two_pow_of_mul_self {G : Type*} [Group G] {t : G} (ht : t * t = 1) :
    ∃ k : ℕ, orderOf t = 2 ^ k := by
  have h : orderOf t ∣ 2 ^ 1 := orderOf_dvd_of_pow_eq_one (by rw [pow_one, sq, ht])
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨k, hk⟩

theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 11 - 1 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

theorem orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem orderOf_two_zmod_nineteen : orderOf (2 : ZMod 19) = 18 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 :=
  (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

theorem orderOf_two_zmod_seventeen : orderOf (2 : ZMod 17) = 8 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

theorem orderOf_two_zmod_thirteen : orderOf (2 : ZMod 13) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

theorem orderOf_y_eq_four {G : Type*} [Group G] {A m : G} (hA : A * A = m) (hm : m * m = 1)
    (hm1 : m ≠ 1) : orderOf A = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : A ^ 2 = m := by rw [sq]; exact hA
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := A) (by rw [pow_one, h2]; exact hm1)
    (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, h2, sq]; exact hm)
  simpa using h

theorem perm_fin_exists_orderOf_four {m : ℕ} (hm : 4 ≤ m) :
    ∃ σ : Equiv.Perm (Fin m), orderOf σ = 4 := by
  let l : List (Fin m) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
  have hnd : l.Nodup := by
    simp [l, List.nodup_cons, Fin.ext_iff]
  refine ⟨List.formPerm l, ?_⟩
  have hlen : ∀ x : Fin m, l ≠ [x] := fun x h => by
    have := congrArg List.length h
    simp [l] at this
  have hcyc : (List.formPerm l).IsCycle := List.isCycle_formPerm hnd (by simp [l])
  rw [hcyc.orderOf, List.supportFinset_formPerm_of_nodup l hnd hlen, List.toFinset_card_of_nodup hnd]
  simp [l]

open Equiv in
theorem perm_fin_six_orderOf_ne_fifteen (σ : Perm (Fin 6)) : orderOf σ ≠ 15 := by
  classical
  intro h
  have hmem : ∀ a ∈ σ.cycleType, a ∣ 15 := fun a ha => h ▸ Perm.dvd_of_mem_cycleType ha
  have hsum : σ.cycleType.sum ≤ 6 := by
    rw [Perm.sum_cycleType]
    exact (Finset.card_le_univ _).trans (by simp)
  have hle : ∀ a ∈ σ.cycleType, a ≤ 6 := fun a ha =>
    (Multiset.le_sum_of_mem ha).trans hsum
  have hlcm := Perm.lcm_cycleType σ
  have hex : ∀ d : ℕ, ¬ 15 ∣ d → ∃ a ∈ σ.cycleType, ¬ a ∣ d := by
    intro d hd
    by_contra hc
    push Not at hc
    have : σ.cycleType.lcm ∣ d := Multiset.lcm_dvd.2 hc
    rw [hlcm, h] at this
    exact hd this
  obtain ⟨a, ha, ha5⟩ := hex 5 (by norm_num)
  obtain ⟨b, hb, hb3⟩ := hex 3 (by norm_num)
  have ha3 : a = 3 := by
    have h1 := hmem a ha
    have h2 := Perm.two_le_of_mem_cycleType ha
    have h4 := hle a ha
    interval_cases a <;> omega
  have hb5 : b = 5 := by
    have h1 := hmem b hb
    have h2 := Perm.two_le_of_mem_cycleType hb
    have h4 := hle b hb
    interval_cases b <;> omega
  subst ha3 hb5
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have h5t : 5 ∈ t := by
    rw [ht, Multiset.mem_cons] at hb
    exact hb.resolve_left (by norm_num)
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem h5t
  rw [ht, hu, Multiset.sum_cons, Multiset.sum_cons] at hsum
  omega

theorem perm_three_pow_three_eq_one_of_odd {g : Equiv.Perm (Fin 3)} (hg : Odd (orderOf g)) :
    g ^ 3 = 1 := by
  have h6 : g ^ 6 = 1 := by
    have : ∀ x : Equiv.Perm (Fin 3), x ^ 6 = 1 := by decide +kernel
    exact this g
  have hm : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hgcd := pow_gcd_eq_one.2 ⟨hm, h6⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.gcd (orderOf g) 6 := ⟨_, rfl⟩
  rw [← hd] at hgcd
  have hd1 : d ∣ 6 := hd ▸ Nat.gcd_dvd_right _ _
  have hd2 : Odd d := hd ▸ hg.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hd3 : d ∣ 3 := by
    have hle : d ≤ 6 := Nat.le_of_dvd (by norm_num) hd1
    rw [Nat.odd_iff] at hd2
    interval_cases d <;> omega
  obtain ⟨k, hk⟩ := hd3
  have h3 : g ^ 3 = g ^ (d * k) := congrArg (fun n => g ^ n) hk
  rw [pow_mul, hgcd, one_pow] at h3
  exact h3

theorem pow_prime_eq_one_of_card_eq_sq {Q : Type*} [Group Q] {p : ℕ} [hp : Fact p.Prime]
    (hQ : Nat.card Q = p ^ 2) (hcyc : ¬ IsCyclic Q) (x : Q) : x ^ p = 1 := by
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact pow_ne_zero 2 hp.out.ne_zero)
  obtain ⟨m, hm, hx⟩ := (Nat.dvd_prime_pow hp.out).1 (hQ ▸ orderOf_dvd_natCard x)
  interval_cases m
  · rw [pow_zero, orderOf_eq_one_iff] at hx
    rw [hx, one_pow]
  · rw [pow_one] at hx
    rw [← hx, pow_orderOf_eq_one]
  · exact absurd (isCyclic_of_orderOf_eq_card x (hx.trans hQ.symm)) hcyc

theorem pow_three_eq_one_of_odd_orderOf {g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)}
    (hg : Odd (orderOf g)) : g ^ 3 = 1 := by
  have h6 : g ^ 6 = 1 := by
    have : ∀ x : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), x ^ 6 = 1 := by decide +kernel
    exact this g
  have hm : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hgcd := pow_gcd_eq_one.2 ⟨hm, h6⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.gcd (orderOf g) 6 := ⟨_, rfl⟩
  rw [← hd] at hgcd
  have hd1 : d ∣ 6 := hd ▸ Nat.gcd_dvd_right _ _
  have hd2 : Odd d := hd ▸ hg.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hd3 : d ∣ 3 := by
    have hle : d ≤ 6 := Nat.le_of_dvd (by norm_num) hd1
    rw [Nat.odd_iff] at hd2
    interval_cases d <;> omega
  obtain ⟨k, hk⟩ := hd3
  have h3 : g ^ 3 = g ^ (d * k) := congrArg (fun n => g ^ n) hk
  rw [pow_mul, hgcd, one_pow] at h3
  exact h3

theorem primary_regular_coprime_iff {G : Type*} [Group G] {p : ℕ}
    (x y : G) (e : ℕ) (hx : orderOf x ∣ p ^ e) (hy : Nat.Coprime p (orderOf y))
    (hxy : Commute x y) : Nat.Coprime p (orderOf (x * y)) ↔ x = 1 := by
  have hcop : Nat.Coprime (orderOf x) (orderOf y) := (hy.pow_left e).of_dvd_left hx
  rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime hcop, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨h1, -⟩
    exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd (h1.pow_left e).symm hx)
  · rintro rfl
    simpa using hy

theorem qp_mem_of_sq_mem_of_odd {H : Type} [Group H] {K : Subgroup H} {x : H}
    (hx : x ^ 2 ∈ K) (hodd : Odd (orderOf x)) : x ∈ K := by
  obtain ⟨k, hk⟩ := hodd
  have hpow : x ^ (2 * k + 1) = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one x
  have e : x = (x ^ 2) ^ (k + 1) := by
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, hpow, one_mul]
  rw [e]
  exact K.pow_mem hx _

theorem s1t_mem_zpowers_of_prime {X : Type*} [Group X] {x c : X} (hx : orderOf x = 3)
    (hc : c ∈ Subgroup.zpowers x) (hc1 : c ≠ 1) : x ∈ Subgroup.zpowers c := by
  have hc3 : c ^ 3 = 1 := by
    obtain ⟨i, rfl⟩ := hc
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx, pow_orderOf_eq_one,
      one_zpow]
  have hco : orderOf c = 3 := orderOf_eq_prime hc3 hc1
  have hle : Subgroup.zpowers c ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hc
  have : Finite (Subgroup.zpowers x) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hx]; norm_num)
  have heq : Subgroup.zpowers c = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hco])
  rw [heq]
  exact Subgroup.mem_zpowers x

theorem s39a1_tq_eq_one {G : Type*} [Group G] {a b c : G} (hbc : Commute b c)
    (habc : a = b * c) {m n : ℕ} (ha : a ^ 2 ^ m = 1) (hb : b ^ 2 ^ n = 1)
    (hc : Odd (orderOf c)) : c = 1 := by
  have ha' : a ^ 2 ^ (m + n) = 1 := by rw [pow_add, pow_mul, ha, one_pow]
  have hb' : b ^ 2 ^ (m + n) = 1 := by rw [pow_add, pow_mul', hb, one_pow]
  have h1 : c ^ 2 ^ (m + n) = 1 := by
    have e : a ^ 2 ^ (m + n) = b ^ 2 ^ (m + n) * c ^ 2 ^ (m + n) := by rw [habc, hbc.mul_pow]
    rw [ha', hb', one_mul] at e
    exact e.symm
  have hdvd : orderOf c ∣ 2 ^ (m + n) := orderOf_dvd_of_pow_eq_one h1
  have hcop : Nat.Coprime (orderOf c) (2 ^ (m + n)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hc)
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hcop hdvd)

theorem sec47_conj_of_odd {G : Type} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hr : Odd (orderOf (a * b))) :
    ∃ g ∈ Subgroup.closure ({a, b} : Set G), g * a * g⁻¹ = b := by
  obtain ⟨k, hk⟩ := hr
  set ρ : G := a * b with hρdef
  have hρr : ρ ^ (2 * k + 1) = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one ρ
  have hρa : a * ρ * a = ρ⁻¹ := by
    rw [hρdef, mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right ha]
    calc a * (a * b) * a = (a * a) * b * a := by simp only [mul_assoc]
      _ = b * a := by rw [ha, one_mul]
  have hconj : ∀ n : ℕ, a * ρ ^ n * a = (ρ ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      have e : a * ρ ^ (n + 1) * a = (a * ρ ^ n * a) * (a * ρ * a) := by
        calc a * ρ ^ (n + 1) * a = a * (ρ ^ n * ρ) * a := by rw [pow_succ]
          _ = a * ρ ^ n * ρ * a := by simp only [mul_assoc]
          _ = a * ρ ^ n * (a * a) * ρ * a := by rw [ha, mul_one]
          _ = (a * ρ ^ n * a) * (a * ρ * a) := by simp only [mul_assoc]
      rw [e, ih, hρa, ← mul_inv_rev, ← pow_succ']
  set s : G := ρ ^ k with hsdef
  have hss : s * s * ρ = 1 := by
    rw [hsdef, ← pow_add, ← pow_succ]
    convert hρr using 2
    ring
  have hss' : s * s = ρ⁻¹ := eq_inv_of_mul_eq_one_left hss
  have hinv2 : s⁻¹ * s⁻¹ = ρ := by
    rw [← mul_inv_rev, hss', inv_inv]
  refine ⟨s, Subgroup.pow_mem _ (Subgroup.mul_mem _
    (Subgroup.subset_closure (Set.mem_insert _ _))
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) k, ?_⟩
  have h1 : a * s * a = s⁻¹ := hconj k
  have hsa : s * a = a * s⁻¹ := by
    calc s * a = (a * a) * s * a := by rw [ha, one_mul]
      _ = a * (a * s * a) := by simp only [mul_assoc]
      _ = a * s⁻¹ := by rw [h1]
  calc s * a * s⁻¹ = (a * s⁻¹) * s⁻¹ := by rw [hsa]
    _ = a * (s⁻¹ * s⁻¹) := by simp only [mul_assoc]
    _ = a * ρ := by rw [hinv2]
    _ = b := by
      rw [hρdef]
      calc a * (a * b) = (a * a) * b := by simp only [mul_assoc]
        _ = b := by rw [ha, one_mul]

theorem seven_le_of_orderOf_three {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : orderOf ((q : ℕ) : ZMod p) = 3) : 7 ≤ p := by
  have := Fact.mk hp
  have h0 : ((q : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_zero] at h
    omega
  have h3 : 3 ∣ p - 1 := by
    rw [← h]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  omega

theorem sft_zpowers_cases {K : Type} [Group K] {t : K} (ht : orderOf t = 2) {x : K}
    (hx : x ∈ Subgroup.zpowers t) : x = 1 ∨ x = t := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have ht2 : t ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq, ← ht]; exact pow_orderOf_eq_one t
  have hn : t ^ n = t ^ (n % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n 2, zpow_add, zpow_mul]
    rw [ht2, one_zpow, mul_one]
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · left; rw [hn, h0, zpow_zero]
  · right; rw [hn, h1, zpow_one]

theorem sq_eq_one_of_orderOf {A : Type*} [Group A] {a : A} (ha : orderOf a = 2) : a ^ 2 = 1 := by
  rw [← ha, pow_orderOf_eq_one]

theorem sq_eq_one_of_orderOf_two {M : Type*} [Group M] {u : M} (hu : orderOf u = 2) :
    u * u = 1 ∧ u ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 (by rw [hu])
  · rw [h, orderOf_one] at hu
    omega

theorem sq_ne_one_of_orderOf_four {G : Type*} [Group G] {k : G} (hk : orderOf k = 4) :
    k * k ≠ 1 := by
  intro h
  have := orderOf_dvd_of_pow_eq_one (show k ^ 2 = 1 by rw [sq]; exact h)
  rw [hk] at this
  norm_num at this

theorem three_dvd_card_of_orderOf {G : Type*} [Group G] {R : Subgroup G} {g : G} (hg : g ∈ R)
    (h3 : orderOf g = 3) : 3 ∣ Nat.card R := by
  have h := orderOf_dvd_natCard (⟨g, hg⟩ : R)
  rwa [Subgroup.orderOf_mk, h3] at h

theorem zpow_eq_zpow_iff {X : Type*} [Group X] {y : X} {k : ℕ}
    (hy : orderOf y = 2 ^ k) (a b : ℤ) : y ^ a = y ^ b ↔ (2 : ℤ) ^ k ∣ b - a := by
  rw [zpow_eq_zpow_iff_modEq, hy, Int.modEq_iff_dvd]
  push_cast
  rfl

theorem zpow_involution {G : Type*} [Group G] {t : G} (ht : orderOf t = 2) (k : ℤ) :
    t ^ k = 1 ∨ t ^ k = t := by
  rw [← zpow_mod_orderOf, ht]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    rw [show (k % ((2 : ℕ) : ℤ)) = 0 from h, zpow_zero]
  · right
    rw [show (k % ((2 : ℕ) : ℤ)) = 1 from h, zpow_one]

open Subgroup in
theorem zpowers_eq_of_mem_zpowers_of_orderOf_eq_three {Y : Type*} [Group Y] {a x : Y}
    (hx : orderOf x = 3) (hax : a ∈ zpowers x) (ha1 : a ≠ 1) : zpowers a = zpowers x := by
  have hdvd : orderOf a ∣ 3 := by
    have := Subgroup.orderOf_dvd_natCard (zpowers x) hax
    rwa [Nat.card_zpowers, hx] at this
  have hord : orderOf a = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) ha1
    · exact h
  have : Finite (zpowers x) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hx]; norm_num)
  refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hax) ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, hx, hord]

theorem zpowers_eq_of_orderOf_prime_local {Q : Type} [Group Q] [Finite Q] {r : ℕ} (hr : r.Prime)
    {v x : Q} (hv : orderOf v = r) (hx : x ∈ Subgroup.zpowers v) (hx1 : x ≠ 1) :
    Subgroup.zpowers x = Subgroup.zpowers v := by
  have hle : Subgroup.zpowers x ≤ Subgroup.zpowers v := Subgroup.zpowers_le.mpr hx
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hpow : (v ^ i) ^ r = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hv, pow_orderOf_eq_one,
      one_zpow]
  have hord : orderOf (v ^ i) = r := by
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | h1
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact h1
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hord, hv])

section

open Equiv
variable {G : Type} [Group G] [Finite G] {z : G}

end

section

open Equiv
variable {H : Type*} [Group H]

theorem mem_zpowers_order_two_iff (z x : H) (hz : orderOf z = 2) :
    x ∈ Subgroup.zpowers z ↔ x = 1 ∨ x = z := by
  classical
  have hfin : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
  rw [hfin.mem_zpowers_iff_mem_range_orderOf, hz]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, h⟩
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact Or.inl (by simpa only [pow_zero] using h.symm)
    · exact Or.inr (by simpa only [pow_one] using h.symm)
  · intro h
    rcases h with h | h
    · exact ⟨0, by decide, (pow_zero z).trans h.symm⟩
    · exact ⟨1, by decide, (pow_one z).trans h.symm⟩

end

section

open Equiv
variable {Ω : Type*}

theorem apply_eq_self_of_sq_apply_eq {σ : Perm Ω} (hodd : Odd (orderOf σ)) {i : Ω}
    (h : σ (σ i) = i) : σ i = i := by
  obtain ⟨r, hr⟩ := hodd
  have h2 : (σ ^ 2) i = i := by rw [pow_two, Perm.mul_apply, h]
  have hpow : (σ ^ (2 * r + 1)) i = i := by rw [← hr, pow_orderOf_eq_one, Perm.one_apply]
  rwa [pow_succ', pow_mul, Perm.mul_apply, Perm.pow_apply_eq_self_of_apply_eq_self h2] at hpow

end

section

open Equiv Equiv.Perm
variable {G : Type} [Group G] [Finite G] {b : G}

omit [Finite G] in
theorem zpow_eq_one_of_two_pow (hb : orderOf b = 3) {k : ℤ} {n : ℕ}
    (h : (b ^ k) ^ (2 ^ n) = 1) : b ^ k = 1 := by
  rw [← zpow_natCast, ← zpow_mul] at h
  have h1 : (3 : ℤ) ∣ k * 2 ^ n := by
    have := orderOf_dvd_iff_zpow_eq_one.2 h
    rw [hb] at this
    exact_mod_cast this
  have h3 : (3 : ℤ) ∣ k := by
    have hp : Prime (3 : ℤ) := Int.prime_three
    rcases hp.dvd_or_dvd h1 with h | h
    · exact h
    · exfalso
      have := hp.dvd_of_dvd_pow h
      omega
  exact orderOf_dvd_iff_zpow_eq_one.1 (by rw [hb]; exact_mod_cast h3)

end

section

open Matrix
variable {G : Type*} [Group G]

theorem commute_of_odd_of_sq {g a : G} (hodd : Odd (orderOf g)) (h : g * g * a = a * (g * g)) :
    g * a = a * g := by
  obtain ⟨k, hk⟩ := hodd
  have hgk : g = (g * g) ^ (k + 1) := by
    have h5 : g ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one g
    calc g = g ^ (2 * k + 1) * g := by rw [h5, one_mul]
      _ = g ^ (2 * k + 2) := by rw [← pow_succ]
      _ = (g * g) ^ (k + 1) := by rw [← sq, ← pow_mul]; ring_nf
  have h6 : Commute g a := by
    rw [hgk]
    exact Commute.pow_left h (k + 1)
  exact h6.eq

theorem odd_conj {x y : G} (hx : x * x = 1) (hy : y * y = 1) {m : ℕ}
    (hm : orderOf (x * y) = 2 * m + 1) : (x * y) ^ m * x * ((x * y) ^ m)⁻¹ = y := by
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hxu : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
    calc x * (x * y) * x⁻¹ = (x * x) * y * x⁻¹ := by group
      _ = y⁻¹ * x⁻¹ := by rw [hx, one_mul, hyi]
      _ = (x * y)⁻¹ := by rw [_root_.mul_inv_rev]
  have hpow : x * (x * y) ^ m * x⁻¹ = ((x * y) ^ m)⁻¹ := by
    rw [← conj_pow, hxu, inv_pow]
  have hord : (x * y) ^ (2 * m + 1) = 1 := by rw [← hm]; exact pow_orderOf_eq_one _
  have h2m : (x * y) ^ (2 * m) = (x * y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hord]
  calc (x * y) ^ m * x * ((x * y) ^ m)⁻¹ = (x * y) ^ m * x * (x * (x * y) ^ m * x⁻¹) := by
        rw [hpow]
    _ = (x * y) ^ m * (x * x) * (x * y) ^ m * x⁻¹ := by group
    _ = (x * y) ^ (2 * m) * x⁻¹ := by rw [hx, mul_one, ← pow_add, two_mul]
    _ = y := by rw [h2m, _root_.mul_inv_rev, hxi, hyi, mul_assoc, hx, mul_one]

end

section

open Matrix MatrixGroups
variable {G : Type} [Group G]

theorem exists_odd_pow [Finite G] (x : G) : ∃ k : ℕ, Odd (orderOf (x ^ 2 ^ k)) := by
  obtain ⟨a, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := orderOf x) (orderOf_pos x).ne'
  refine ⟨a, ?_⟩
  rw [orderOf_pow' x (by positivity), hn, Nat.gcd_mul_right_left,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact hm

end

section

open MulAction
variable {G : Type*} [Group G]

theorem minimalPeriod_dvd_orderOf {α : Type*} [MulAction G α] (g : G) (X : α) :
    Function.minimalPeriod (fun x => g • x) X ∣ orderOf g := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  change (fun x => g • x)^[orderOf g] X = X
  rw [smul_iterate]
  simp [pow_orderOf_eq_one]

theorem orderOf_mul_conj {c ρ s : G} (hc : c * ρ = ρ * c) :
    orderOf (ρ * (c * s * c⁻¹)) = orderOf (ρ * s) := by
  have : ρ * (c * s * c⁻¹) = c * (ρ * s) * c⁻¹ := by
    calc ρ * (c * s * c⁻¹) = (ρ * c) * s * c⁻¹ := by group
      _ = (c * ρ) * s * c⁻¹ := by rw [hc]
      _ = c * (ρ * s) * c⁻¹ := by group
  rw [this]
  exact (MulAut.conj c).orderOf_eq (ρ * s)

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem eq_or_eq_inv_of_mem_zpowers_of_sq_ne_one {y v : G} (hy : orderOf y = 4) (hv : v ∈ zpowers y)
    (hv2 : v * v ≠ 1) : v = y ∨ v = y⁻¹ := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hv
  have hy4 : y ^ 4 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  have hmod : y ^ i = y ^ (i % 4) := by
    have := zpow_mod_orderOf y i
    rw [hy] at this
    simpa using this.symm
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hi with h | h | h | h
  · exfalso; apply hv2; rw [hmod, h]; simp
  · left; rw [hmod, h]; simp
  · exfalso; apply hv2; rw [hmod, h]
    calc y ^ (2 : ℤ) * y ^ (2 : ℤ) = y ^ 4 := by simp only [zpow_ofNat]; group
      _ = 1 := hy4
  · right; rw [hmod, h]
    have : y ^ (3 : ℤ) * y = 1 := by
      calc y ^ (3 : ℤ) * y = y ^ 4 := by simp only [zpow_ofNat]; group
        _ = 1 := hy4
    exact eq_inv_of_mul_eq_one_left this

theorem ggSix_normalizer_zpowers_le_centralizer [Finite G] {t : G}
    (ht : orderOf t = 2) : normalizer (zpowers t : Set G) ≤ centralizer {t} := by
  classical
  intro g hg
  rw [mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  have h1 : g * z * g⁻¹ ∈ zpowers z := (mem_normalizer_iff.1 hg z).1 (mem_zpowers z)
  rw [mem_zpowers_iff_mem_range_orderOf, ht, Finset.mem_image] at h1
  obtain ⟨k, hk, hkeq⟩ := h1
  rw [Finset.mem_range] at hk
  interval_cases k
  · exfalso
    rw [pow_zero, eq_comm, mul_inv_eq_one, mul_eq_left] at hkeq
    rw [hkeq, orderOf_one] at ht
    exact absurd ht (by norm_num)
  · rw [pow_one, eq_comm, mul_inv_eq_iff_eq_mul] at hkeq
    exact hkeq.symm

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem odd_card_of_no_involution {X : Subgroup G} (h : ∀ x ∈ X, orderOf x ≠ 2) :
    Odd (Nat.card X) := by
  by_contra hodd
  have h2 : 2 ∣ Nat.card X := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := X) 2 h2
  exact h x x.2 (by rwa [Subgroup.orderOf_coe])

end

section

open Subgroup
variable {G : Type*} [Group G] {R : Subgroup G} {p : ℕ}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem eq_zpowers_of_card_eq_prime (hp : p.Prime) (hR : Nat.card R = p) {r : G} (hr : r ∈ R)
    (hr1 : r ≠ 1) : zpowers r = R := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hR]; exact hp.ne_zero)
  refine le_antisymm (zpowers_le.mpr hr) fun b hb => ?_
  have hcard : Nat.card (Subgroup.zpowers (⟨r, hr⟩ : R)) = Nat.card R := by
    have hdvd : Nat.card (Subgroup.zpowers (⟨r, hr⟩ : R)) ∣ Nat.card R :=
      Subgroup.card_subgroup_dvd_card _
    rw [hR] at hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exfalso
      have hbot : Subgroup.zpowers (⟨r, hr⟩ : R) = ⊥ :=
        Subgroup.eq_bot_of_card_eq _ h1
      have hmem : (⟨r, hr⟩ : R) ∈ (⊥ : Subgroup R) :=
        hbot ▸ Subgroup.mem_zpowers _
      rw [Subgroup.mem_bot] at hmem
      exact hr1 (by simpa [Subtype.ext_iff] using hmem)
    · exact hp'.trans hR.symm
  have htop : Subgroup.zpowers (⟨r, hr⟩ : R) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ hcard
  obtain ⟨k, hk⟩ : (⟨b, hb⟩ : R) ∈ Subgroup.zpowers (⟨r, hr⟩ : R) := by
    rw [htop]; exact Subgroup.mem_top _
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end

section

open Subgroup
variable {G : Type} [Group G]

theorem comm_of_sq_comm {g y : G} (hodd : Odd (orderOf g)) (h : g ^ 2 * y = y * g ^ 2) :
    g * y = y * g := by
  obtain ⟨k, hk⟩ := hodd
  have hg : g = (g ^ 2) ^ (k + 1) := by
    rw [← pow_mul, show 2 * (k + 1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  have hc : Commute (g ^ 2) y := h
  rw [hg]
  exact (hc.pow_left (k + 1)).eq

theorem eq_or_inv_of_orderOf_four [Finite G] {K : Subgroup G} (hK : IsCyclic K)
    {a x : G} (ha : a ∈ K) (hx : x ∈ K) (ha4 : orderOf a = 4) (hx4 : orderOf x = 4) :
    x = a ∨ x = a⁻¹ := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have h4 : 4 ∣ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← ha4]
    exact Subgroup.orderOf_dvd_natCard K ha
  have h := IsCyclic.card_orderOf_eq_totient (α := K) h4
  rw [show Nat.totient 4 = 2 by decide] at h
  have hne : (⟨a, ha⟩ : K) ≠ ⟨a⁻¹, K.inv_mem ha⟩ := by
    intro he
    have h1 : a * a = 1 := by
      have h' : a = a⁻¹ := congrArg Subtype.val he
      calc a * a = a * a⁻¹ := by rw [← h']
        _ = 1 := mul_inv_cancel a
    have h2 : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h1])
    rw [ha4] at h2
    exact absurd h2 (by decide)
  have hsub : ({⟨a, ha⟩, ⟨a⁻¹, K.inv_mem ha⟩} : Finset K) ⊆
      Finset.univ.filter fun y : K => orderOf y = 4 := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    rcases hy with rfl | rfl
    · exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk, ha4]⟩
    · exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk, orderOf_inv, ha4]⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair hne])
  have hxm : (⟨x, hx⟩ : K) ∈ Finset.univ.filter fun y : K => orderOf y = 4 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk, hx4]⟩
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with h1 | h1
  · exact Or.inl (congrArg Subtype.val h1)
  · exact Or.inr (congrArg Subtype.val h1)

theorem ne_inv_of_orderOf_three {a : G} (ha : orderOf a = 3) : a ≠ a⁻¹ := by
  intro h
  have h2 : a ^ 2 = 1 := by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel a
  have := orderOf_dvd_of_pow_eq_one h2
  rw [ha] at this
  omega

theorem orderOf_conj_eq_two (hc : center G = ⊥) {s : G} (hs : orderOf s = 2) :
    orderOf (MulAut.conj s) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hs2 : s ^ 2 = 1 := by rw [← hs]; exact pow_orderOf_eq_one s
  refine orderOf_eq_prime (by rw [← map_pow, hs2, map_one]) ?_
  intro h1
  have hmem : s ∈ center G := by
    rw [mem_center_iff]
    intro g
    have hg : s * g * s⁻¹ = g := by
      have := congrArg (fun φ : MulAut G => φ g) h1
      simpa only [MulAut.conj_apply, MulAut.one_apply] using this
    calc g * s = s * g * s⁻¹ * s := by rw [hg]
      _ = s * g := by group
  rw [hc, mem_bot] at hmem
  rw [hmem, orderOf_one] at hs
  exact absurd hs (by norm_num)

theorem sec123_eq_one_of_odd_two {x : G} (hodd : Odd (orderOf x))
    (h2 : ∃ m : ℕ, x ^ (2 ^ m) = 1) : x = 1 := by
  obtain ⟨m, hm⟩ := h2
  have hdvd : orderOf x ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one hm
  have hcop : Nat.Coprime (orderOf x) (2 ^ m) :=
    (Nat.coprime_two_right.mpr hodd).pow_right m
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd)

theorem sec41_order_of_comm {d e : G} (hd : d * d = 1) (he : e * e = 1)
    (hc : d * e = e * d) : orderOf (d * e) = 2 ∨ Odd (orderOf (d * e)) := by
  have hpow : (d * e) ^ 2 = 1 := by
    rw [sq]
    calc d * e * (d * e) = d * (e * d) * e := by group
      _ = d * (d * e) * e := by rw [hc]
      _ = (d * d) * (e * e) := by group
      _ = 1 := by rw [hd, he, mul_one]
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | h1
  · right
    rw [h1]
    exact odd_one
  · left
    exact h1

theorem sec5_klein_mem {t z x : G} (ht2 : orderOf t = 2) (hz2 : orderOf z = 2)
    (htz : t * z = z * t) (hx : x ∈ zpowers t ⊔ zpowers z) :
    x = 1 ∨ x = t ∨ x = z ∨ x = t * z := by
  have ht1 : t * t = 1 := by rw [← pow_two, ← ht2, pow_orderOf_eq_one]
  have hz1 : z * z = 1 := by rw [← pow_two, ← hz2, pow_orderOf_eq_one]
  have htz' : z * t = t * z := htz.symm
  have ht_mul_tz : t * (t * z) = z := by rw [← mul_assoc, ht1, one_mul]
  have hz_mul_tz : z * (t * z) = t := by rw [← mul_assoc, htz', mul_assoc, hz1, mul_one]
  have htz_mul_t : (t * z) * t = z := by rw [mul_assoc, htz', ← mul_assoc, ht1, one_mul]
  have htz_mul_z : (t * z) * z = t := by rw [mul_assoc, hz1, mul_one]
  have htz_mul_tz : (t * z) * (t * z) = 1 := by
    rw [mul_assoc, ← mul_assoc z t z, htz', mul_assoc, hz1, mul_one, ht1]
  let W : Subgroup G :=
    { carrier := ({1, t, z, t * z} : Set G)
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp only [one_mul, mul_one, ht1, hz1, htz', ht_mul_tz, hz_mul_tz, htz_mul_t,
            htz_mul_z, htz_mul_tz, true_or, or_true]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        · left; simp
        · right; left; exact inv_eq_of_mul_eq_one_right ht1
        · right; right; left; exact inv_eq_of_mul_eq_one_right hz1
        · right; right; right
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hz1, inv_eq_of_mul_eq_one_right ht1, htz'] }
  have htW : t ∈ W := by
    change t ∈ ({1, t, z, t * z} : Set G)
    simp
  have hzW : z ∈ W := by
    change z ∈ ({1, t, z, t * z} : Set G)
    simp
  have hxW : x ∈ W :=
    (sup_le (Subgroup.zpowers_le.mpr htW) (Subgroup.zpowers_le.mpr hzW)) hx
  change x ∈ ({1, t, z, t * z} : Set G) at hxW
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxW

theorem sec7l77_orderOf_s {t : G} (ht : orderOf t = 2) (g : G) : orderOf (g⁻¹ * t * g) = 2 := by
  have h := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) t
  simpa [MulAut.conj_apply, ht] using h

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_eq_normalizer_zpowers {z : G} (hz2 : orderOf z = 2) :
    centralizer ({z} : Set G) = normalizer ((Subgroup.zpowers z : Subgroup G) : Set G) := by
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hz2
    omega
  apply le_antisymm
  · have h0 : centralizer ((Subgroup.zpowers z : Subgroup G) : Set G) =
        centralizer ({z} : Set G) := by
      rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    intro n hn
    exact Subgroup.centralizer_le_normalizer _ (by rw [h0]; exact hn)
  · intro n hn
    have h1 : n * z * n⁻¹ ∈ Subgroup.zpowers z :=
      (Subgroup.mem_normalizer_iff.1 hn z).1 (Subgroup.mem_zpowers z)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
    have hk2 : z ^ k = z ^ (k % 2) := by
      have := (zpow_mod_orderOf z k).symm
      rw [hz2] at this
      simpa using this
    rw [Subgroup.mem_centralizer_singleton_iff]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · exfalso
      rw [h, zpow_zero] at hk2
      rw [hk2] at hk
      apply hz1
      have : n * z * n⁻¹ = 1 := hk.symm
      simpa using this
    · rw [h, zpow_one] at hk2
      rw [hk2] at hk
      have h3 := hk.symm
      rw [mul_inv_eq_iff_eq_mul] at h3
      exact h3

theorem exists_gen_of_card_prime {p : ℕ} [Fact p.Prime] {P : Subgroup G} (hP : Nat.card P = p) :
    ∃ g : G, orderOf g = p ∧ P = zpowers g := by
  have : IsCyclic P := isCyclic_of_prime_card hP
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
  have hord : orderOf (g : G) = p := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, hP]
  refine ⟨g, hord, (eq_of_le_of_card_ge ?_ ?_).symm⟩
  · exact zpowers_le.2 g.2
  · rw [Nat.card_zpowers, hord, hP]

omit [Finite G] in
theorem ggExists_ne_one_of_card {p : ℕ} (hp : p.Prime) {E : Subgroup G}
    (hE : Nat.card E = p ^ 2) : ∃ t ∈ E, t ≠ 1 := by
  by_contra h
  push Not at h
  have : E = ⊥ := (Subgroup.eq_bot_iff_forall E).mpr h
  rw [this, Subgroup.card_bot] at hE
  have := hp.one_lt
  have h2 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) this
  omega

omit [Finite G] in
theorem mem_of_odd_of_two_pow_mem {H : Subgroup G} {x : G} (hx : Odd (orderOf x))
    {k : ℕ} (h : x ^ 2 ^ k ∈ H) : x ∈ H := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
    (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hx))
  exact hm ▸ H.pow_mem h m

omit [Finite G] in
theorem mem_of_sq_mem_of_odd_orderOf {K : Subgroup G} {o : G} (ho : Odd (orderOf o)) (h2 : o ^ 2 ∈ K) :
    o ∈ K := by
  obtain ⟨j, hj⟩ := ho
  have h1 : o = (o ^ 2) ^ (j + 1) := by
    rw [← pow_mul]
    have : o ^ (2 * j + 1) = 1 := by rw [← hj]; exact pow_orderOf_eq_one o
    calc o = o * o ^ (2 * j + 1) := by rw [this, mul_one]
      _ = o ^ (2 * (j + 1)) := by rw [← pow_succ']; ring_nf
  rw [h1]
  exact pow_mem h2 _

omit [Finite G] in
theorem sq_eq_one_of_odd {f : G} (hodd : Odd (orderOf f)) (h : f * f = 1) : f = 1 := by
  have hdvd : orderOf f ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2
  · exact orderOf_eq_one_iff.1 h1
  · exact absurd hodd (by rw [h2]; decide)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem odd_orderOf_of_mem_inf (hZ : Odd (Nat.card (center ↥L))) {d : G} (hdL : d ∈ L)
    (hdC : d ∈ centralizer (L : Set G)) : Odd (orderOf d) := by
  have hdZ : (⟨d, hdL⟩ : ↥L) ∈ center ↥L :=
    mem_center_iff.mpr fun y => Subtype.ext ((mem_centralizer_iff.mp hdC) y y.2)
  have h1 := Subgroup.orderOf_dvd_natCard (center ↥L) hdZ
  rw [Subgroup.orderOf_mk] at h1
  exact hZ.of_dvd_nat h1

omit [Finite G] in
theorem t_not_mem_of_center_eq_bot (hZ : center L = ⊥) {t : G}
    (htC : t ∈ centralizer (L : Set G)) (ht : orderOf t = 2) : t ∉ L := by
  intro htL
  have hz : (⟨t, htL⟩ : L) ∈ center L :=
    mem_center_iff.2 fun l => Subtype.ext (mem_centralizer_iff.1 htC l l.2)
  rw [hZ, mem_bot] at hz
  have h1 : t = 1 := congrArg Subtype.val hz
  rw [h1, orderOf_one] at ht
  exact absurd ht (by decide)

end

section

open Subgroup
variable {H : Type*} [Group H]

theorem eq_one_of_mem_zpowers {ζ w : H} (hζ : orderOf ζ = 3)
    (hw : w ∈ zpowers ζ) (hw2 : w * w = 1) : w = 1 := by
  have h1 : orderOf w ∣ 3 := hζ ▸ orderOf_dvd_of_mem_zpowers hw
  have h2 : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one (by rwa [sq])
  have h3 : orderOf w ∣ Nat.gcd 3 2 := Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.1 (by simpa using h3)

end

section

open Subgroup
variable {M : Type*} [Group M]

theorem mem_zpowers_of_prime {y z : M} (hp : (orderOf y).Prime) (hz : z ∈ zpowers y)
    (hz1 : z ≠ 1) : y ∈ zpowers z := by
  have hle : zpowers z ≤ zpowers y := zpowers_le.mpr hz
  have hdvd : orderOf z ∣ orderOf y := orderOf_dvd_of_mem_zpowers hz
  have hoz : orderOf z = orderOf y := by
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hz1
    · exact h
  have hfin : (orderOf y) ≠ 0 := hp.ne_zero
  have : Finite (zpowers y) := by
    have := Nat.card_zpowers y
    exact Nat.finite_of_card_ne_zero (by rw [this]; exact hfin)
  have heq : zpowers z = zpowers y := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hoz]
  rw [heq]
  exact mem_zpowers y

end

section

open Subgroup
variable {P : Type*} [Group P]

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem mem_zpowers_mul_self_of_odd {g : X} (hg : Odd (orderOf g)) : g ∈ zpowers (g * g) := by
  obtain ⟨s, hs⟩ := hg
  have : (g * g) ^ (s + 1) = g := by
    rw [← pow_two, ← pow_mul, show 2 * (s + 1) = orderOf g + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have h2 : (g * g) ^ (s + 1) ∈ zpowers (g * g) := pow_mem (mem_zpowers _) _
  rwa [this] at h2

end

section

open Subgroup
variable {X : Type} [Group X]

end

section

open Subgroup
variable {Y : Type*} [Group Y]

theorem exists_two_mul_odd [Finite Y] (d : Y) :
    ∃ u ∈ zpowers d, ∃ v ∈ zpowers d, d = u * v ∧ (∃ k : ℕ, u ^ (2 ^ k) = 1) ∧
      Odd (orderOf v) := by
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos d).ne'
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hm)
  have hb := Nat.gcd_eq_gcd_ab (2 ^ k) m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hb
  refine ⟨d ^ ((m : ℤ) * Nat.gcdB (2 ^ k) m), zpow_mem (mem_zpowers d) _,
    d ^ (((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m), zpow_mem (mem_zpowers d) _, ?_, ⟨k, ?_⟩, ?_⟩
  · rw [← zpow_add, add_comm, ← hb, zpow_one]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, ← Nat.cast_mul, ← hn, zpow_mul,
      zpow_natCast, pow_orderOf_eq_one, one_zpow]
  · refine Odd.of_dvd_nat hm (orderOf_dvd_of_pow_eq_one ?_)
    rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, ← Nat.cast_mul, mul_comm m, ← hn,
      zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

end

section

open Subgroup
variable {Y : Type} [Group Y]

theorem mem_of_mul_self_mem_of_odd {N : Subgroup Y} {w : Y} (h : w * w ∈ N) (hodd : Odd (orderOf w)) :
    w ∈ N := by
  obtain ⟨j, hj⟩ := hodd
  have h1 : w ^ (2 * j + 1) = 1 := by rw [← hj]; exact pow_orderOf_eq_one w
  have h3 : w ^ (2 * j + 1) = (w * w) ^ j * w := by rw [pow_succ, pow_mul, sq]
  rw [h3] at h1
  have h2 : w = ((w * w) ^ j)⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [h2]
  exact N.inv_mem (N.pow_mem h j)

end

section

open Subgroup
variable {Y : Type} {P : Type} [Group Y] [Group P] (e : Y ≃* P)

theorem orderOf_congr (τ : MulAut Y) : orderOf (MulAut.congr e τ) = orderOf τ :=
  MulEquiv.orderOf_eq _ τ

end

section

open Subgroup Module
variable {G : Type} [Group G] {x : G}

theorem pow_three_of_orderOf (hx3 : orderOf x = 3) : x ^ 3 = 1 := by
  rw [← hx3]
  exact pow_orderOf_eq_one x

end

section

open scoped Classical
variable {H : Type u} [Group H]

end

section

open scoped IsMulCommutative
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem three_dvd_card_of_surjective {K : Subgroup G} {X : Type*} [Group X] (α : ↥K →* X)
    (hα : Function.Surjective α) {g : X} (hg : orderOf g = 3) : 3 ∣ Nat.card K := by
  obtain ⟨k, rfl⟩ := hα g
  rw [← hg]
  exact (orderOf_map_dvd α k).trans (orderOf_dvd_natCard k)

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem exists_two_part [Finite G] (t : G) :
    ∃ t₂ t₀ : G, t₂ ∈ Subgroup.zpowers t ∧ t₀ ∈ Subgroup.zpowers t ∧ t = t₂ * t₀ ∧
      (∃ k : ℕ, t₂ ^ 2 ^ k = 1) ∧ Odd (orderOf t₀) := by
  obtain ⟨k, r, hr, hord⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos t).ne'
  have hcop : Nat.Coprime (2 ^ k) r := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hr)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have ht1 : t ^ ((2 ^ k * r : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
  refine ⟨t ^ (b * (r : ℤ)), t ^ (a * ((2 ^ k : ℕ) : ℤ)), ⟨b * r, rfl⟩,
    ⟨a * ((2 ^ k : ℕ) : ℤ), rfl⟩, ?_, ⟨k, ?_⟩, ?_⟩
  · rw [← zpow_add]
    have : b * (r : ℤ) + a * ((2 ^ k : ℕ) : ℤ) = 1 := by linear_combination hab
    rw [this, zpow_one]
  · rw [← zpow_natCast, ← zpow_mul]
    have : b * (r : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((2 ^ k * r : ℕ) : ℤ) * b := by push_cast; ring
    rw [this, zpow_mul, ht1, one_zpow]
  · refine hr.of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)
    rw [← zpow_natCast, ← zpow_mul]
    have : a * ((2 ^ k : ℕ) : ℤ) * (r : ℤ) = ((2 ^ k * r : ℕ) : ℤ) * a := by push_cast; ring
    rw [this, zpow_mul, ht1, one_zpow]

end

section

open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G]

theorem eq_one_or_eq_of_mem_zpowers_of_orderOf [Finite G] {g x : G} (hg : orderOf g = 2)
    (hx : x ∈ Subgroup.zpowers g) : x = 1 ∨ x = g := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, hg] at hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  interval_cases k <;> simp

end

section

open scoped IsMulCommutative Pointwise MatrixGroups
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem cube_eq_one_of_orderOf {z : X} (hz : orderOf z = 3) : z ^ 3 = 1 :=
  hz ▸ pow_orderOf_eq_one z

theorem exists_conj_of_not_four_dvd (h4 : ¬ 4 ∣ Nat.card X) {a b : X} (ha : orderOf a = 2)
    (hb : orderOf b = 2) : ∃ g : X, g * a * g⁻¹ = b := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Nat.card X := ha ▸ orderOf_dvd_natCard a
  have hfac : (Nat.card X).factorization 2 = 1 := by
    have h1 : 1 ≤ (Nat.card X).factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two Nat.card_pos.ne').mp h2
    have h3 : (Nat.card X).factorization 2 < 2 := by
      by_contra h3
      replace h3 := not_lt.mp h3
      exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h3)
    omega
  have hcard : ∀ x : X, orderOf x = 2 →
      Nat.card (Subgroup.zpowers x) = 2 ^ (Nat.card X).factorization 2 := fun x hx => by
    rw [Nat.card_zpowers, hx, hfac, pow_one]
  let Sa := Sylow.ofCard (Subgroup.zpowers a) (hcard a ha)
  let Sb := Sylow.ofCard (Subgroup.zpowers b) (hcard b hb)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X Sa Sb
  refine ⟨g, ?_⟩
  have hmem : g * a * g⁻¹ ∈ Subgroup.zpowers b := by
    have : g * a * g⁻¹ ∈ ((g • Sa : Sylow 2 X) : Subgroup X) := by
      rw [Sylow.coe_subgroup_smul]
      exact ⟨a, Subgroup.mem_zpowers a, rfl⟩
    rw [hg] at this
    exact this
  rw [mem_zpowers_iff_mem_range_orderOf, hb] at hmem
  simp only [Finset.mem_image, Finset.mem_range] at hmem
  obtain ⟨k, hk, hkb⟩ := hmem
  interval_cases k
  · exfalso
    rw [pow_zero] at hkb
    have : a = 1 := by
      have := congrArg (fun y => g⁻¹ * y * g) hkb
      simpa [mul_assoc] using this.symm
    rw [this, orderOf_one] at ha
    omega
  · rw [pow_one] at hkb
    exact hkb.symm

end

section

open scoped MatrixGroups
open Subgroup
variable {G : Type} [Group G]

theorem exists_mul_two_odd [Finite G] (n : G) :
    ∃ a ∈ zpowers n, ∃ b ∈ zpowers n, n = a * b ∧ (∃ k : ℕ, a ^ 2 ^ k = 1) ∧ Odd (orderOf b) := by
  obtain ⟨k, m, hm, hN⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos n).ne'
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  have hb := Nat.gcd_eq_gcd_ab (2 ^ k) m
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at hb
  set α := Nat.gcdA (2 ^ k) m
  set β := Nat.gcdB (2 ^ k) m
  have hNz : ((orderOf n : ℕ) : ℤ) = (2 ^ k : ℕ) * (m : ℤ) := by rw [hN, Nat.cast_mul]
  have hone : n ^ ((orderOf n : ℕ) : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
  refine ⟨n ^ ((m : ℤ) * β), zpow_mem (mem_zpowers n) _, n ^ (((2 ^ k : ℕ) : ℤ) * α),
    zpow_mem (mem_zpowers n) _, ?_, ⟨k, ?_⟩, ?_⟩
  · rw [← zpow_add, add_comm, ← hb, zpow_one]
  · rw [← zpow_natCast, ← zpow_mul]
    have : (m : ℤ) * β * ((2 ^ k : ℕ) : ℤ) = ((orderOf n : ℕ) : ℤ) * β := by rw [hNz]; ring
    rw [this, zpow_mul, hone, one_zpow]
  · apply hm.of_dvd_nat
    apply orderOf_dvd_of_pow_eq_one
    rw [← zpow_natCast, ← zpow_mul]
    have : ((2 ^ k : ℕ) : ℤ) * α * (m : ℤ) = ((orderOf n : ℕ) : ℤ) * α := by rw [hNz]; ring
    rw [this, zpow_mul, hone, one_zpow]

end

section

open scoped MatrixGroups
variable {G : Type*} [Group G]

end

section

open scoped MatrixGroups
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
theorem mem_of_normal_of_not_dvd_relIndex {N M : Subgroup Y}
    (hN : (N.subgroupOf M).Normal) {p : ℕ} (hp : p.Prime) (hidx : ¬ p ∣ N.relIndex M) {x : Y}
    (hx : x ∈ M) {k : ℕ} (hk : x ^ (p ^ k) = 1) : x ∈ N := by
  have := hN
  let x' : M := ⟨x, hx⟩
  let q : M ⧸ N.subgroupOf M := QuotientGroup.mk x'
  have h1 : q ^ (p ^ k) = 1 := by
    change QuotientGroup.mk (x' ^ (p ^ k)) = 1
    have : x' ^ (p ^ k) = 1 := Subtype.ext (by simpa using hk)
    rw [this]
    rfl
  have h2 : orderOf q ∣ N.relIndex M := orderOf_dvd_natCard q
  have h3 : orderOf q ∣ p ^ k := orderOf_dvd_of_pow_eq_one h1
  have hcop : Nat.Coprime (p ^ k) (N.relIndex M) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hidx)
  have h4 : orderOf q = 1 := Nat.eq_one_of_dvd_coprimes hcop h3 h2
  have h5 : q = 1 := orderOf_eq_one_iff.mp h4
  exact (QuotientGroup.eq_one_iff x').1 h5

end

section

open scoped MatrixGroups Pointwise
variable {G : Type} [Group G]

theorem conj_eq_of_odd_of_eq_mul {x b a : G} (hx : Odd (orderOf x))
    (hxa : x * a = a * x) (ha : a * a = 1) (hxb : x * b * x⁻¹ = b * a) : x * b * x⁻¹ = b := by
  have hpow : ∀ k : ℕ, x ^ k * b * (x ^ k)⁻¹ = b * a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hxak : x * a ^ k * x⁻¹ = a ^ k := by
        rw [(Commute.pow_right hxa k).eq]
        group
      calc x ^ (k + 1) * b * (x ^ (k + 1))⁻¹ = x * (x ^ k * b * (x ^ k)⁻¹) * x⁻¹ := by group
        _ = x * b * x⁻¹ * (x * a ^ k * x⁻¹) := by rw [ih]; group
        _ = b * a ^ (k + 1) := by rw [hxb, hxak, pow_succ']; group
  obtain ⟨m, hm⟩ := hx
  have h1 := hpow (orderOf x)
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one, hm] at h1
  have h2 : a ^ (2 * m + 1) = a := by
    rw [pow_succ, pow_mul, sq, ha, one_pow, one_mul]
  rw [h2] at h1
  rw [hxb]
  exact h1.symm

end

section

open scoped MatrixGroups commutatorElement
open Subgroup
variable {H : Type*} [Group H]

theorem mem_of_odd_of_relIndex {N O : Subgroup H} (hOn : (O.subgroupOf N).Normal)
    {k : ℕ} (hk : O.relIndex N = 2 ^ k) {x : H} (hxN : x ∈ N) (hx : Odd (orderOf x)) : x ∈ O := by
  set x' : N := ⟨x, hxN⟩
  have h1 : x' ^ (O.subgroupOf N).index ∈ O.subgroupOf N := Subgroup.pow_index_mem _ x'
  rw [← Subgroup.relIndex, hk] at h1
  have hcop : (2 ^ k).Coprime (orderOf x') := by
    rw [Subgroup.orderOf_mk]
    exact Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hx)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have h2 : x' ∈ O.subgroupOf N := by
    rw [← hm]
    exact (O.subgroupOf N).pow_mem h1 m
  exact mem_subgroupOf.mp h2

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] {z : G} (hz : orderOf z = 2) [Finite G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} {M : Type*} [Group G] [Group M] {L₀ : Subgroup G} {P : Subgroup M}

theorem orderOf_psi (φ : L₀ ≃* P) {x : G} (hx : x ∈ L₀) :
    orderOf ((φ ⟨x, hx⟩ : P) : M) = orderOf x := by
  rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem mem_zpowers_three {g x : G} (hg : orderOf g = 3)
    (hx : x ∈ zpowers g) : x = 1 ∨ x = g ∨ x = g⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_mod_orderOf, hg]
  have hk : k % ((3 : ℕ) : ℤ) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨ k % ((3 : ℕ) : ℤ) = 2 := by omega
  rcases hk with hk | hk | hk <;> rw [hk]
  · left; exact zpow_zero g
  · right; left; exact zpow_one g
  · right; right
    rw [eq_inv_iff_mul_eq_one, ← zpow_add_one, show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by norm_num,
      zpow_natCast, ← hg, pow_orderOf_eq_one]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem sec64_unique_inv {X : Subgroup G} (hX : IsCyclic X) {a b : G}
    (ha : a ∈ X) (hb : b ∈ X) (ha2 : orderOf a = 2) (hb2 : orderOf b = 2) : a = b := by
  have := Fintype.ofFinite X
  have hx : orderOf (⟨a, ha⟩ : X) = 2 := by rwa [Subgroup.orderOf_mk]
  have hy : orderOf (⟨b, hb⟩ : X) = 2 := by rwa [Subgroup.orderOf_mk]
  have h := IsCyclic.card_orderOf_eq_totient (hx ▸ orderOf_dvd_card : 2 ∣ Fintype.card X)
  rw [Nat.totient_two] at h
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have hxa : (⟨a, ha⟩ : X) ∈ ({c} : Finset X) :=
    hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hya : (⟨b, hb⟩ : X) ∈ ({c} : Finset X) :=
    hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  rw [Finset.mem_singleton] at hxa hya
  exact congrArg Subtype.val (hxa.trans hya.symm)

end

section

open scoped Pointwise
open Subgroup
variable {X : Type*} [Group X] [Finite X] {p : ℕ}

omit [Finite X] in
theorem zpowers_inf_eq_bot_of_notMem (hp : p.Prime) {E : Subgroup X} {t : X}
    (ht : orderOf t = p) (htE : t ∉ E) : zpowers t ⊓ E = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (zpowers t) = p := by rw [Nat.card_zpowers, ht]
  have : Fact (Nat.card (zpowers t)).Prime := ⟨by rw [hcard]; exact hp⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card (E.subgroupOf (zpowers t)) with h | h
  · rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hx.1⟩ : zpowers t) ∈ E.subgroupOf (zpowers t) := hx.2
    rw [h, mem_bot] at this
    exact mem_bot.2 (congrArg Subtype.val this)
  · exfalso
    apply htE
    have : (⟨t, mem_zpowers t⟩ : zpowers t) ∈ E.subgroupOf (zpowers t) := by
      rw [h]; exact mem_top _
    exact this

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem eq_inv_of_mem_zpowers {y z : G} (hy3 : orderOf y = 3) (hz : z ∈ Subgroup.zpowers y)
    (hz1 : z ≠ 1) (hzy : z ≠ y) : z = y⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hy : y ^ (3 : ℕ) = 1 := by rw [← hy3]; exact pow_orderOf_eq_one y
  have hk : y ^ (k % (3 : ℕ)) = y ^ k := by
    have := zpow_mod_orderOf y k
    rwa [hy3] at this
  have hk3 : k % (3 : ℕ) = 0 ∨ k % (3 : ℕ) = 1 ∨ k % (3 : ℕ) = 2 := by omega
  rcases hk3 with h | h | h
  · exact absurd (by rw [← hk, h, zpow_zero]) hz1
  · exact absurd (by rw [← hk, h, zpow_one]) hzy
  · rw [← hk, h]
    have : y ^ (2 : ℤ) = y ^ (2 : ℕ) := by norm_cast
    rw [this]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]; exact hy

theorem qcConjConj {t : G} (ht : orderOf t = 2) (x : G) :
    t * (t * x * t⁻¹) * t⁻¹ = x := by
  have htt : t * t = 1 := by rw [← sq, ← ht, pow_orderOf_eq_one]
  calc t * (t * x * t⁻¹) * t⁻¹ = (t * t) * x * (t * t)⁻¹ := by group
    _ = x := by rw [htt, inv_one, one_mul, mul_one]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem orderOf_sq_of_four {t : G} (ht : orderOf t = 4) : orderOf (t ^ 2) = 2 := by
  rw [orderOf_pow_of_dvd (by norm_num) (by rw [ht]; norm_num), ht]

end

section

open scoped Pointwise
variable {M : Type*} [Group M] {s : M} (hs : orderOf s = 2)

include hs in
theorem card_zpowers_eq_two : Nat.card (Subgroup.zpowers s) = 2 := by
  rw [Nat.card_zpowers, hs]

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ] [Finite Γ]

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem eq_or_inv_of_cyc [Finite G] {K : Subgroup G} (hK : IsCyclic K) {a x : G}
    (ha : a ∈ K) (hx : x ∈ K) (ha4 : orderOf a = 4) (hx4 : orderOf x = 4) : x = a ∨ x = a⁻¹ := by
  classical
  have := Fintype.ofFinite K
  have h4 : 4 ∣ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← ha4]
    exact Subgroup.orderOf_dvd_natCard K ha
  have h := IsCyclic.card_orderOf_eq_totient (α := K) h4
  rw [show Nat.totient 4 = 2 by decide] at h
  have hne : (⟨a, ha⟩ : K) ≠ ⟨a⁻¹, inv_mem ha⟩ := by
    intro he
    have h1 : a * a = 1 := by
      have h' : a = a⁻¹ := congrArg Subtype.val he
      calc a * a = a * a⁻¹ := by rw [← h']
        _ = 1 := mul_inv_cancel a
    have h2 : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h1])
    rw [ha4] at h2
    exact absurd h2 (by decide)
  have hsub : ({⟨a, ha⟩, ⟨a⁻¹, inv_mem ha⟩} : Finset K) ⊆
      Finset.univ.filter fun y : K => orderOf y = 4 := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    rcases hy with rfl | rfl
    · exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk, ha4]⟩
    · exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk, orderOf_inv, ha4]⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair hne])
  have hxm : (⟨x, hx⟩ : K) ∈ Finset.univ.filter fun y : K => orderOf y = 4 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk, hx4]⟩
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with h1 | h1
  · exact Or.inl (congrArg Subtype.val h1)
  · exact Or.inr (congrArg Subtype.val h1)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem exists_involution_of_even [Finite G] {A : Subgroup G} (h : Even (Nat.card A)) :
    ∃ t ∈ A, orderOf t = 2 := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) 2 (even_iff_two_dvd.mp h)
  exact ⟨x, x.2, by rw [Subgroup.orderOf_coe]; exact hx⟩

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem sec34S_inf_zpowers {s : G} (hs : orderOf s = 3) {K : Subgroup G} (hK : s ∉ K) :
    K ⊓ zpowers s = ⊥ := by
  have hord : Nat.card (zpowers s) = 3 := by rw [Nat.card_zpowers, hs]
  have hadvd : Nat.card (K ⊓ zpowers s : Subgroup G) ∣ 3 := by
    have := Subgroup.card_dvd_of_le (inf_le_right : (K ⊓ zpowers s : Subgroup G) ≤ zpowers s)
    rwa [hord] at this
  rcases (Nat.dvd_prime Nat.prime_three).mp hadvd with h | h
  · exact Subgroup.eq_bot_of_card_eq _ h
  · exfalso
    apply hK
    have heq := Subgroup.eq_of_le_of_card_ge
      (inf_le_right : (K ⊓ zpowers s : Subgroup G) ≤ zpowers s) (by rw [h, hord])
    have : s ∈ (K ⊓ zpowers s : Subgroup G) := by
      rw [heq]
      exact mem_zpowers _
    exact (mem_inf.mp this).1

theorem t6_mem_of_pow {p : ℕ} {c : G} {L : Subgroup G} {n : ℕ}
    (hord : ∃ j : ℕ, orderOf c = p ^ j) (hn : Nat.Coprime p n) (hcn : c ^ n ∈ L) : c ∈ L := by
  obtain ⟨j, hj⟩ := hord
  have hcop : (orderOf c).Coprime n := by rw [hj]; exact Nat.Coprime.pow_left j hn
  have hord' : orderOf (c ^ n) = orderOf c := Nat.Coprime.orderOf_pow hcop
  have hle : Subgroup.zpowers (c ^ n) ≤ Subgroup.zpowers c := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers c) n
  have heq : Subgroup.zpowers (c ^ n) = Subgroup.zpowers c := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hord']
  have : c ∈ Subgroup.zpowers (c ^ n) := by rw [heq]; exact Subgroup.mem_zpowers c
  exact (Subgroup.zpowers_le.2 hcn) this

end

section

open scoped commutatorElement
open Subgroup
variable {N : Type} [Group N] [Finite N]

theorem fix_eq_one (hN : Nat.card N = 8) {σ : MulAut N}
    (hσ : orderOf σ = 7) {n : N} (hn : σ n = n) : n = 1 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hG : IsPGroup 7 (Subgroup.zpowers σ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hσ]; norm_num)
  have hmod := hG.card_modEq_card_fixedPoints N
  have hfix : MulAction.fixedPoints (Subgroup.zpowers σ) N = {x | σ x = x} := by
    ext x
    simp only [MulAction.mem_fixedPoints, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact h ⟨σ, Subgroup.mem_zpowers σ⟩
    · intro h m
      have hm : m.1 ∈ MulAction.stabilizer (MulAut N) x := by
        have : Subgroup.zpowers σ ≤ MulAction.stabilizer (MulAut N) x :=
          (Subgroup.zpowers_le).2 (by rw [MulAction.mem_stabilizer_iff]; exact h)
        exact this m.2
      exact MulAction.mem_stabilizer_iff.1 hm
  rw [hfix, hN] at hmod
  by_contra hne
  have h2 : 2 ≤ ({x | σ x = x} : Set N).ncard := by
    have hsub : ({1, n} : Set N) ⊆ {x | σ x = x} := by
      intro y hy
      rcases hy with rfl | rfl
      · exact map_one σ
      · exact hn
    calc 2 = ({1, n} : Set N).ncard := (Set.ncard_pair (Ne.symm hne)).symm
      _ ≤ _ := Set.ncard_le_ncard hsub
  have h8 : ({x | σ x = x} : Set N).ncard ≤ 8 := by
    rw [← hN, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  rw [Nat.card_coe_set_eq] at hmod
  have hc : ({x | σ x = x} : Set N).ncard = 8 := by
    unfold Nat.ModEq at hmod
    omega
  have hall : ({x | σ x = x} : Set N) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, hN, hc]
  have hone : σ = 1 := by
    ext x
    have : x ∈ ({x | σ x = x} : Set N) := by rw [hall]; trivial
    exact this
  rw [hone, orderOf_one] at hσ
  omega

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem mem_of_sq_mem_of_odd {H : Subgroup X} {x : X} (hx : Odd (orderOf x)) (hxx : x * x ∈ H) :
    x ∈ H := by
  obtain ⟨j, hj⟩ := hx
  have e : x = (x * x) ^ (j + 1) := by
    rw [← sq, ← pow_mul, show 2 * (j + 1) = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  rw [e]
  exact pow_mem hxx _

end

section

open scoped commutatorElement
variable {A : Type*} [Group A] {z : A}

end

section

open scoped commutatorElement
variable {E : Type*} [Group E]

theorem eq_one_of_sq_eq_one_of_odd {z : E} (hz : z ^ 2 = 1) (hodd : Odd (orderOf z)) : z = 1 := by
  by_contra h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime hz h] at hodd
  exact Nat.not_odd_iff_even.mpr even_two hodd

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem mul_sq_eq_mul_sq_comm {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (h4 : orderOf (x * y) = 4) : (x * y) ^ 2 = (y * x) ^ 2 := by
  have hinv : (x * y)⁻¹ = y * x := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy]
  have hx4 : (x * y) ^ 4 = 1 := h4 ▸ pow_orderOf_eq_one (x * y)
  rw [← hinv, inv_pow, eq_inv_iff_mul_eq_one, ← pow_add]
  exact hx4

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

set_option linter.unusedSectionVars false in
theorem orderOf_isConj {x y : G} (h : IsConj x y) : orderOf y = orderOf x := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  have := (MulAut.conj c).orderOf_eq x
  simpa [MulAut.conj_apply] using this

omit [Group G] in
theorem two_power_of_orderOf [Group G] {w : G} (h : orderOf w = 2) :
    ∃ n : ℕ, w ^ (2 ^ n) = 1 :=
  ⟨1, by have := pow_orderOf_eq_one w; rwa [h, ← pow_one 2] at this⟩

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem odd_orderOf_of_odd_card {H : Subgroup G} (hH : Odd (Nat.card H)) {x : G} (hx : x ∈ H) :
    Odd (orderOf x) :=
  hH.of_dvd_nat (Subgroup.orderOf_dvd_natCard H hx)

theorem v_zpowers_inf_eq_bot {M : Subgroup G} {c : G} (hc : orderOf c = 3) (hcM : c ∉ M) :
    Subgroup.zpowers c ⊓ M = ⊥ := by
  have hd : Nat.card (Subgroup.zpowers c ⊓ M : Subgroup G) ∣ 3 := by
    rw [← hc, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exact Subgroup.card_eq_one.mp h
  · exfalso
    apply hcM
    have : Subgroup.zpowers c ⊓ M = Subgroup.zpowers c :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, ← hc, Nat.card_zpowers])
    have hh : c ∈ Subgroup.zpowers c ⊓ M := by rw [this]; exact Subgroup.mem_zpowers c
    exact hh.2

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
theorem eq_sup_zpowers_of_index_prime (hp : p.Prime) {A D : Subgroup G} (hAD : A ≤ D)
    (hidx : (A.subgroupOf D).index = p) {d : G} (hdD : d ∈ D) (hdA : d ∉ A) :
    A ⊔ Subgroup.zpowers d = D := by
  have hMD : A ⊔ Subgroup.zpowers d ≤ D := sup_le hAD (Subgroup.zpowers_le.2 hdD)
  have hAM : A ≤ A ⊔ Subgroup.zpowers d := le_sup_left
  have hmul := Subgroup.relIndex_mul_relIndex A (A ⊔ Subgroup.zpowers d) D hAM hMD
  have hAD' : A.relIndex D = p := hidx
  rw [hAD'] at hmul
  rcases (Nat.dvd_prime hp).1 (Dvd.intro _ hmul) with h1 | h1
  · exfalso
    have : A ⊔ Subgroup.zpowers d ≤ A := (Subgroup.relIndex_eq_one.1 h1)
    exact hdA (this (Subgroup.mem_sup_right (Subgroup.mem_zpowers d)))
  · rw [h1] at hmul
    have h2 : (A ⊔ Subgroup.zpowers d).relIndex D = 1 :=
      Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one p).symm)
    exact le_antisymm hMD (Subgroup.relIndex_eq_one.1 h2)

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {s : G}

theorem sq_ne_one_of_orderOf_eq_four (hs : orderOf s = 4) : s ^ 2 ≠ 1 := by
  intro h
  have := orderOf_dvd_of_pow_eq_one h
  rw [hs] at this
  omega

end

section

open scoped commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem orderOf_conj_two {w : H} (hw : orderOf w = 2) (c : H) : orderOf (c * w * c⁻¹) = 2 := by
  have h1 := MulEquiv.orderOf_eq (MulAut.conj c) w
  rw [MulAut.conj_apply] at h1
  rw [h1]; exact hw

end

section

open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem centerEq_orderOf_two {u : K} (hu2 : u ^ 2 = 1) (hu1 : u ≠ 1) : orderOf u = 2 :=
  orderOf_eq_prime hu2 hu1

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem eq_one_of_mem_center_of_not_dvd {p : ℕ} (hp : p.Prime)
    (hZ : ¬ p ∣ Nat.card (Subgroup.center X)) {z : X} (hz : z ∈ Subgroup.center X)
    (hzp : z ^ p = 1) : z = 1 := by
  have hord : orderOf z ∣ p := orderOf_dvd_of_pow_eq_one hzp
  have hord2 : orderOf z ∣ Nat.card (Subgroup.center X) := Subgroup.orderOf_dvd_natCard _ hz
  have hcop : Nat.Coprime p (Nat.card (Subgroup.center X)) := (hp.coprime_iff_not_dvd).2 hZ
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop hord hord2)

end

section

open scoped commutatorElement
variable {Γ : Type} [Group Γ]

end

section

variable {A : Type} [Group A]

theorem mem_zpowers_of_ne_one' [Finite A] {x y : A} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p)
    (hy : y ∈ Subgroup.zpowers x) (hy1 : y ≠ 1) : x ∈ Subgroup.zpowers y := by
  have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := (Subgroup.zpowers_le).mpr hy
  have hdvd : orderOf y ∣ p := hx ▸ orderOf_dvd_of_mem_zpowers hy
  have hoy : orderOf y = p := by
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hy1
    · exact h
  have heq : Subgroup.zpowers y = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hoy, hx])
  rw [heq]
  exact Subgroup.mem_zpowers x

end

section

variable {E : Type*} [Group E] {p : ℕ} [hp : Fact p.Prime]

theorem exists_ne_one_of_card_eq_prime {L : Subgroup E} (hL : Nat.card L = p) :
    ∃ l ∈ L, l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have : L = ⊥ := (Subgroup.eq_bot_iff_forall L).mpr hcon
  rw [this, Subgroup.card_bot] at hL
  exact hp.out.one_lt.ne hL

end

section

variable {G : Type*} [Group G]

theorem involution_card_odd [Finite G] (hG : Even (Nat.card G)) :
    Odd (Nat.card {x : G // orderOf x = 2}) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hσ : Equiv.inv G ^ 2 ^ 1 = 1 := by
    ext x
    simp only [pow_one, sq, Equiv.Perm.mul_apply, Equiv.inv_apply, inv_inv, Equiv.Perm.one_apply]
  have hmod := Equiv.Perm.card_compl_supportFinset_modEq hσ
  have hcompl : (Equiv.inv G).supportFinsetᶜ =
      insert 1 (Finset.univ.filter fun x : G => orderOf x = 2) := by
    ext x
    simp only [Finset.mem_compl, Equiv.Perm.mem_supportFinset_iff, Equiv.inv_apply, ne_eq, not_not,
      Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases h1 : x = 1
      · exact Or.inl h1
      · refine Or.inr (orderOf_eq_prime ?_ h1)
        rw [sq]
        nth_rewrite 1 [← hx]
        exact inv_mul_cancel x
    · rintro (rfl | hx)
      · exact inv_one
      · exact inv_eq_self_of_orderOf_eq_two hx
  rw [hcompl, Finset.card_insert_of_notMem (by simp)] at hmod
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.odd_iff]
  rw [Nat.card_eq_fintype_card] at hG
  obtain ⟨m, hm⟩ := hG
  unfold Nat.ModEq at hmod
  omega

theorem mul_self_mul_self_eq_one {a : G} (ha3 : orderOf a = 3) : a * a * a = 1 := by
  have h := pow_orderOf_eq_one a
  rw [ha3] at h
  simpa [pow_succ] using h

theorem mul_self_of_orderOf_eq_two {a : G} (h : orderOf a = 2) : a * a = 1 := by
  rw [← pow_two, ← h, pow_orderOf_eq_one]

theorem odd_card_of_no_order_two [Finite G] (M : Subgroup G)
    (h : ∀ t ∈ M, orderOf t ≠ 2) : Odd (Nat.card M) := by
  by_contra hev
  have h2 : 2 ∣ Nat.card M := (Nat.not_odd_iff_even.mp hev).two_dvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
  exact h x.1 x.2 (by rw [Subgroup.orderOf_coe]; exact hx)

theorem orderOf_eq_four_of_mul_self {s : G} (h1 : s * s ≠ 1) (h2 : (s * s) * (s * s) = 1) :
    orderOf s = 4 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := s)
    (by simpa [pow_two] using h1) (by
      show s ^ 4 = 1
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
      exact h2)
  simpa using h

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem mem_of_odd_index {N : Subgroup G} [N.Normal] (hN : Odd N.index) {x : G} {k : ℕ}
    (hx : orderOf x = 2 ^ k) : x ∈ N := by
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have h1 : orderOf (x : G ⧸ N) ∣ 2 ^ k := hx ▸ orderOf_map_dvd (QuotientGroup.mk' N) x
  have h2 : orderOf (x : G ⧸ N) ∣ N.index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hodd : Odd (2 ^ j) := hj ▸ Odd.of_dvd_nat hN h2
  have hj0 : j = 0 := by
    by_contra hj0
    exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, hj0⟩)
  rw [hj, hj0, pow_zero]

set_option linter.unusedSectionVars false in
theorem mem_zpowers_of_mul_eq {x j n : G} (hx3 : orderOf x = 3) (hjn : j * n = x)
    (hc : j * n = n * j) (hn : Nat.Coprime 3 (orderOf n)) : x ∈ Subgroup.zpowers j := by
  set m := orderOf n with hm
  have hcomm : Commute j n := hc
  have hxm : x ^ m = j ^ m := by
    rw [← hjn, hcomm.mul_pow, hm, pow_orderOf_eq_one, mul_one]
  have hm3 : ¬ 3 ∣ m := fun h => by
    have := Nat.Coprime.eq_one_of_dvd hn h
    omega
  have hmm : (m * m) % 3 = 1 := by
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have hx : x ^ (m * m) = x := by
    rw [← pow_mod_orderOf, hx3, hmm, pow_one]
  have hxj : x = j ^ (m * m) := by
    calc x = x ^ (m * m) := hx.symm
      _ = (x ^ m) ^ m := pow_mul x m m
      _ = (j ^ m) ^ m := by rw [hxm]
      _ = j ^ (m * m) := (pow_mul j m m).symm
  rw [hxj]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers j) _

end

section

variable {G : Type*} [Group G] {c : G}

end

section

variable {G : Type} [Group G]

theorem eq_or_eq_inv_of_orderOf_four {u x : G} (hu : orderOf u = 4) (hx : x ∈ Subgroup.zpowers u)
    (hx4 : orderOf x = 4) : x = u ∨ x = u⁻¹ := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h4 : u ^ 4 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hmod : u ^ (m % 4) = u ^ m := by
    have := zpow_mod_orderOf u m
    rwa [hu] at this
  have hlt : 0 ≤ m % 4 ∧ m % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  rw [← hmod] at hx4 ⊢
  have hc : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hc with h | h | h | h
  · rw [h, zpow_zero, orderOf_one] at hx4
    omega
  · left
    rw [h, zpow_one]
  · exfalso
    rw [h] at hx4
    have hsq : (u ^ (2 : ℤ)) * (u ^ (2 : ℤ)) = 1 := by
      rw [← zpow_add]
      norm_num
      exact_mod_cast h4
    have := orderOf_dvd_of_pow_eq_one (show (u ^ (2 : ℤ)) ^ 2 = 1 by rw [pow_two]; exact hsq)
    rw [hx4] at this
    omega
  · right
    rw [h]
    have : u ^ (3 : ℤ) * u = 1 := by
      rw [← zpow_add_one]
      norm_num
      exact_mod_cast h4
    exact eq_inv_of_mul_eq_one_left this

theorem mem_zpowers_z_of_pow_eq_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {x g : G}
    (hx : orderOf x = p ^ e) (hg : g ∈ Subgroup.zpowers x) (hgp : g ^ p = 1) :
    g ∈ Subgroup.zpowers (x ^ (p ^ (e - 1))) := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have h1 : x ^ (i * (p : ℤ)) = 1 := by rw [zpow_mul, zpow_natCast, hgp]
  have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
  rw [hx] at h2
  have h3 : ((p ^ e : ℕ) : ℤ) = ((p ^ (e - 1) : ℕ) : ℤ) * (p : ℤ) := by
    rw [← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel he]
  rw [h3] at h2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨j, hj⟩ := (mul_dvd_mul_iff_right hp0).1 h2
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨j, ?_⟩
  rw [hj, zpow_mul, zpow_natCast]

theorem orderOf_eq_two_of_involution {x : G} (h1 : x ≠ 1) (h2 : x * x = 1) :
    orderOf x = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [sq]; exact h2) h1

theorem orderOf_mul_of_commute {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hab : a * b = b * a) (hne : a ≠ b) : orderOf (a * b) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha2 : a ^ 2 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hb2 : b ^ 2 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  refine orderOf_eq_prime ?_ ?_
  · rw [Commute.mul_pow hab 2, ha2, hb2, one_mul]
  · intro h
    apply hne
    have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hb2)
    rw [eq_inv_of_mul_eq_one_left h, hbinv]

end

section

variable {G : Type} [Group G] [Finite G]

theorem card_modEq_card_inf_centralizer {p : ℕ} [Fact p.Prime] {y : G} (hy : y ^ p = 1)
    {D : Subgroup G} (hyD : y ∈ Subgroup.normalizer (D : Set G)) :
    Nat.card ↥D ≡ Nat.card ↥(D ⊓ Subgroup.centralizer ({y} : Set G)) [MOD p] := by
  classical
  have _ : Fintype ↥D := Fintype.ofFinite _
  let f : Function.End ↥D := fun d =>
    ⟨y * d * y⁻¹, (Subgroup.mem_normalizer_iff.mp hyD d).mp d.2⟩
  have hfn : ∀ n : ℕ, ∀ d : ↥D, (((f ^ n) d : ↥D) : G) = y ^ n * d * (y ^ n)⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro d
      show (d : G) = y ^ 0 * d * (y ^ 0)⁻¹
      simp
    | succ n ih =>
      intro d
      rw [pow_succ]
      show (((f ^ n) (f d) : ↥D) : G) = _
      rw [ih]
      show y ^ n * (y * d * y⁻¹) * (y ^ n)⁻¹ = y ^ (n + 1) * d * (y ^ (n + 1))⁻¹
      rw [pow_succ]
      group
  have hfp : f ^ p ^ 1 = 1 := by
    funext d
    apply Subtype.ext
    rw [pow_one, hfn, hy, one_mul, inv_one, mul_one]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hfp
  have hfix : Fintype.card (Function.fixedPoints f) =
      Nat.card ↥(D ⊓ Subgroup.centralizer ({y} : Set G)) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun d => ⟨d.1.1, d.1.2, ?_⟩
        invFun := fun c => ⟨⟨c.1, (Subgroup.mem_inf.mp c.2).1⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hd : y * d.1.1 * y⁻¹ = d.1.1 := congrArg Subtype.val d.2
      show (d.1.1 : G) ∈ Subgroup.centralizer ({y} : Set G)
      rw [Subgroup.mem_centralizer_singleton_iff]
      calc d.1.1 * y = (y * d.1.1 * y⁻¹) * y := by rw [hd]
        _ = y * d.1.1 := by group
    · apply Subtype.ext
      show y * c.1 * y⁻¹ = c.1
      have h1 := Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp c.2).2
      rw [← h1]
      group
  rw [hfix, ← Nat.card_eq_fintype_card] at hmod
  exact hmod

omit [Finite G] in
theorem eq_pow_sq_of_odd_orderOf {y : G} (hy : Odd (orderOf y)) : ∃ m : ℕ, y = (y ^ 2) ^ m := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨k + 1, ?_⟩
  rw [← pow_mul]
  have : y ^ (2 * (k + 1)) = y ^ orderOf y * y := by rw [← pow_succ, hk]; congr 1
  rw [this, pow_orderOf_eq_one, one_mul]

omit [Finite G] in
theorem exists_conj_eq_of_odd {w z : G} (hw : w * w = 1) (hz : z * z = 1)
    (ho : Odd (orderOf (w * z))) : ∃ k : ℕ, (w * z) ^ k * w * ((w * z) ^ k)⁻¹ = z := by
  set u := w * z with hu
  obtain ⟨k, hk⟩ := ho
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  have hzu : z * u * z⁻¹ = u⁻¹ := by
    rw [hu, mul_inv_rev, hzi, hwi]
    calc z * (w * z) * z = z * w * (z * z) := by group
      _ = z * w := by rw [hz, mul_one]
  have hwu : w = u * z := by
    rw [hu, mul_assoc, hz, mul_one]
  refine ⟨k, ?_⟩
  have h1 : z * (u ^ k)⁻¹ * z⁻¹ = u ^ k := by
    have : z * u ^ k * z⁻¹ = (u⁻¹) ^ k := by rw [← hzu, conj_pow]
    calc z * (u ^ k)⁻¹ * z⁻¹ = (z * u ^ k * z⁻¹)⁻¹ := by group
      _ = u ^ k := by rw [this, inv_pow, inv_inv]
  have h2 : u ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one u
  calc u ^ k * w * (u ^ k)⁻¹ = u ^ k * u * (z * (u ^ k)⁻¹ * z⁻¹) * z := by rw [hwu]; group
    _ = u ^ (2 * k + 1) * z := by rw [h1, ← pow_succ, ← pow_add]; ring_nf
    _ = z := by rw [h2, one_mul]

omit [Finite G] in
theorem exists_pow_sq_eq {d : G} (hodd : Odd (orderOf d)) :
    ∃ k : ℕ, (d ^ 2) ^ k = d := by
  obtain ⟨m, hm⟩ := hodd
  refine ⟨m + 1, ?_⟩
  rw [← pow_mul, show 2 * (m + 1) = orderOf d + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]

theorem gamma_exists_inv_of_two_dvd {K : Subgroup G} (h : 2 ∣ Nat.card K) :
    ∃ s ∈ K, orderOf s = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥K) 2 h
  exact ⟨x, x.2, (Subgroup.orderOf_coe x).trans hx⟩

omit [Finite G] in
theorem inf_zpowers_eq_bot_of_not_mem' [Finite G] {H : Subgroup G} {w : G} (hw : orderOf w = 3)
    (hwH : w ∉ H) : H ⊓ Subgroup.zpowers w = ⊥ := by
  have hdvd : Nat.card (H ⊓ Subgroup.zpowers w : Subgroup G) ∣ 3 := by
    rw [← hw, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le inf_le_right
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact Subgroup.card_eq_one.mp h1
  · exfalso
    apply hwH
    have heq : H ⊓ Subgroup.zpowers w = Subgroup.zpowers w :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3, Nat.card_zpowers, hw])
    exact (heq ▸ inf_le_left : Subgroup.zpowers w ≤ H) (Subgroup.mem_zpowers w)

omit [Finite G] in
theorem mem_centralizer_of_mem_normalizer {x h : G} (hx : orderOf x = 3)
    (hN : h ∈ Subgroup.normalizer ((Subgroup.zpowers x : Subgroup G) : Set G)) {k : ℕ}
    (hk : h ^ (3 ^ k) = 1) : h ∈ Subgroup.centralizer ({x} : Set G) := by
  have hx3 : x ^ 3 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hx; omega
  have hmem : h * x * h⁻¹ ∈ Subgroup.zpowers x :=
    (Subgroup.mem_normalizer_iff.1 hN x).1 (Subgroup.mem_zpowers x)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem
  have h3 : x ^ (j % 3) = x ^ j := by
    have := zpow_mod_orderOf x j
    rw [hx] at this
    exact_mod_cast this
  have hcases : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hcomm_of : h * x * h⁻¹ = x → h ∈ Subgroup.centralizer ({x} : Set G) := by
    intro hxx
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    calc z * h = (h * z * h⁻¹) * h := by rw [hxx]
      _ = h * z := by group
  rcases hcases with h0 | h1 | h2
  · exfalso
    have h4 : h * x * h⁻¹ = 1 := by rw [← hj, ← h3, h0, zpow_zero]
    have h5 : x = 1 := by
      calc x = h⁻¹ * (h * x * h⁻¹) * h := by group
        _ = 1 := by rw [h4]; group
    exact hx1 h5
  · apply hcomm_of
    rw [← hj, ← h3, h1, zpow_one]
  · exfalso
    have hinv : h * x * h⁻¹ = x⁻¹ := by
      rw [← hj, ← h3, h2]
      have : x ^ (2 : ℤ) = x ^ 2 := zpow_ofNat x 2
      rw [this]
      apply eq_inv_of_mul_eq_one_right
      calc x * x ^ 2 = x ^ 3 := by group
        _ = 1 := hx3
    have hsq : (h * h) * x * (h * h)⁻¹ = x := by
      calc (h * h) * x * (h * h)⁻¹ = h * (h * x * h⁻¹) * h⁻¹ := by group
        _ = h * x⁻¹ * h⁻¹ := by rw [hinv]
        _ = (h * x * h⁻¹)⁻¹ := by group
        _ = x := by rw [hinv, inv_inv]
    have hcomm2 : Commute (h * h) x := by
      have : (h * h) * x = x * (h * h) := by
        calc (h * h) * x = (h * h) * x * (h * h)⁻¹ * (h * h) := by group
          _ = x * (h * h) := by rw [hsq]
      exact this
    have hodd : 2 ∣ 3 ^ k + 1 := by
      have : Odd (3 ^ k) := Odd.pow (by decide)
      exact (Odd.add_one this).two_dvd
    obtain ⟨m, hm⟩ := hodd
    have hhm : h = (h * h) ^ m := by
      calc h = h ^ (3 ^ k) * h := by rw [hk, one_mul]
        _ = h ^ (3 ^ k + 1) := by rw [pow_succ]
        _ = (h * h) ^ m := by rw [hm, pow_mul, pow_two]
    have hcomm1 : h * x = x * h := by
      have : Commute ((h * h) ^ m) x := hcomm2.pow_left m
      rw [← hhm] at this
      exact this.eq
    have h6 : h * x * h⁻¹ = x := by
      calc h * x * h⁻¹ = x * h * h⁻¹ := by rw [hcomm1]
        _ = x := by group
    have h7 : x = x⁻¹ := h6.symm.trans hinv
    have h8 : x ^ 2 = 1 := by
      calc x ^ 2 = x * x := pow_two x
        _ = x * x⁻¹ := by rw [← h7]
        _ = 1 := mul_inv_cancel x
    have h9 : x = 1 := by
      calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
        _ = 1 := by rw [hx3, h8, inv_one, one_mul]
    exact hx1 h9

set_option linter.unusedSectionVars false in
theorem orderOf_conj_inv_mul (n u : G) : orderOf (n⁻¹ * u * n) = orderOf u := by
  have h := MulEquiv.orderOf_eq (MulAut.conj n⁻¹) u
  rwa [MulAut.conj_apply, inv_inv] at h

omit [Finite G] in
theorem perp_orderOf_eq_four {y : G} (h : orderOf (y ^ 2) = 2) :
    orderOf y = 4 := by
  have h4 : y ^ 4 = 1 := by
    have hp := pow_orderOf_eq_one (y ^ 2)
    rwa [h, ← pow_mul] at hp
  have hdvd : orderOf y ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hn2 : ¬ orderOf y ∣ 2 := by
    intro h2
    rw [orderOf_dvd_iff_pow_eq_one.mp h2, orderOf_one] at h
    norm_num at h
  have hle : orderOf y ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < orderOf y := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  interval_cases hy : orderOf y <;> omega

omit [Finite G] in
theorem pow_mul_self_eq_one {c : G} {m : ℕ} (hm : 1 ≤ m) (hoc : orderOf c = 2 ^ m) :
    c ^ 2 ^ (m - 1) * c ^ 2 ^ (m - 1) = 1 ∧ c ^ 2 ^ (m - 1) ≠ 1 := by
  refine ⟨?_, pow_ne_one_of_lt_orderOf (by positivity) (by
    rw [hoc]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
  rw [← sq, ← pow_mul, ← pow_succ, show m - 1 + 1 = m by omega, ← hoc, pow_orderOf_eq_one]

omit [Finite G] in
theorem pt_eq_one_or_sq_of_mem_zpowers {x y : G} (hx : orderOf x = 4)
    (hy : y ∈ Subgroup.zpowers x) (h2 : y * y = 1) : y = 1 ∨ y = x ^ 2 := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have h : (4 : ℤ) ∣ m + m := by
    have := orderOf_dvd_iff_zpow_eq_one.mpr (show x ^ (m + m) = 1 by rw [zpow_add]; exact h2)
    rw [hx] at this
    exact_mod_cast this
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 2) with h4 | h4
  · left
    exact orderOf_dvd_iff_zpow_eq_one.mp (by rw [hx]; push_cast; omega)
  · right
    have h5 : x ^ (m - 2) = 1 := orderOf_dvd_iff_zpow_eq_one.mp (by rw [hx]; push_cast; omega)
    calc x ^ m = x ^ (m - 2) * x ^ (2 : ℤ) := by rw [← zpow_add, sub_add_cancel]
      _ = x ^ 2 := by rw [h5, one_mul, zpow_two, sq]

omit [Finite G] in
theorem zpow_eq_one_or_self_of_orderOf_eq_two {σ : G} (hσ : orderOf σ = 2) (k : ℤ) : σ ^ k = 1 ∨ σ ^ k = σ := by
  have h := zpow_mod_orderOf σ k
  rw [hσ] at h
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left
    rw [← h]; simp [h0]
  · right
    rw [← h]; simp [h1]

theorem zpowers_eq_of_card_prime {p : ℕ} (hp : p.Prime) {S : Subgroup G}
    (hS : Nat.card S = p) {a : G} (ha : a ∈ S) (ha1 : a ≠ 1) : Subgroup.zpowers a = S := by
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha) ?_
  rw [hS, Nat.card_zpowers]
  have hdvd : orderOf a ∣ p := hS ▸ Subgroup.orderOf_dvd_natCard S ha
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) ha1
  · exact h.ge

theorem zpowers_eq_of_cyclic {C : Subgroup G} (hC : IsCyclic ↥C) {x y : G}
    (hx : x ∈ C) (hy : y ∈ C) (h : orderOf x = orderOf y) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  have key : Subgroup.zpowers (⟨x, hx⟩ : ↥C) = Subgroup.zpowers (⟨y, hy⟩ : ↥C) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
      Subgroup.orderOf_mk, Subgroup.orderOf_mk]
    exact h
  have hmap := congrArg (Subgroup.map C.subtype) key
  rwa [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at hmap

theorem zpowers_eq_of_mem {c z : G} (hc3 : orderOf c = 3) (hz : z ∈ Subgroup.zpowers c)
    (hz1 : z ≠ 1) : Subgroup.zpowers z = Subgroup.zpowers c := by
  have hz3 : z ^ 3 = 1 := by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hc3, pow_orderOf_eq_one,
      one_zpow]
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz) ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, hc3, orderOf_eq_prime hz3 hz1]

end

section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
theorem orderOf_mk_eq {c : G} (hcK : c ∈ K) : orderOf (⟨c, hcK⟩ : ↥K) = orderOf c :=
  Subgroup.orderOf_mk c hcK

end

section

variable {H : Type*} [Group H]

theorem inv_eq_pow_orderOf_sub_one [Finite H] (x : H) : x⁻¹ = x ^ (orderOf x - 1) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one]

end

section

variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
theorem exists_sq_eq_of_odd {u : H} (hu : Odd (orderOf u)) : ∃ k : ℕ, u ^ k * u ^ k = u := by
  obtain ⟨m, hm⟩ := hu
  refine ⟨m + 1, ?_⟩
  rw [← pow_add, show m + 1 + (m + 1) = orderOf u + 1 by omega, pow_succ, pow_orderOf_eq_one,
    one_mul]

end

section

variable {K : Type*} [Group K] {y : K}

theorem pow_orderOf_of_mem {t : K} (ht : t ∈ Subgroup.zpowers y) : t ^ orderOf y = 1 := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

end

section

variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem mem_of_pow_mem_of_odd {M : Subgroup K} {x : K} {k : ℕ} (hxk : x ^ 2 ^ k ∈ M)
    (hodd : Odd (orderOf x)) : x ∈ M := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
    (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd))
  rw [← hm]
  exact M.pow_mem hxk m

end

section

variable {W : Type} [Group W]

theorem orderOf_eq_three_of_ne_one {x : W} (h3 : x ^ 3 = 1) (h1 : x ≠ 1) : orderOf x = 3 :=
  orderOf_eq_prime h3 h1

end

section

variable {X : Type} [Group X]

theorem eq_one_of_mul_self_of_odd_orderOf {a : X} (h : a * a = 1) (hodd : Odd (orderOf a)) : a = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hodd.coprime_two_right dvd_rfl
    (orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)))

end

section

variable {Y : Type*} {Γ : Type*} [Group Y] [Group Γ]

theorem gdf_orderOf_congr (e : Y ≃* Γ) (α : MulAut Y) : orderOf (MulAut.congr e α) = orderOf α :=
  MulEquiv.orderOf_eq (MulAut.congr e) α

end

section

variable {Γ : Type*} [Group Γ] [Finite Γ] {p : ℕ}

theorem zpowers_eq_of_mem_zpowers (hp : p.Prime) {x y : Γ} (hxp : x ^ p = 1) (hx1 : x ≠ 1)
    (hy : y ∈ Subgroup.zpowers x) (hy1 : y ≠ 1) : Subgroup.zpowers y = Subgroup.zpowers x := by
  have : Fact p.Prime := ⟨hp⟩
  have hord : orderOf x = p := orderOf_eq_prime hxp hx1
  have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hy
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rcases (Nat.dvd_prime hp).mp (hord ▸ orderOf_dvd_of_mem_zpowers hy) with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hy1
  · rw [Nat.card_zpowers, Nat.card_zpowers, hord, h]

end

section

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem mem_zpowers_of_mem {x r : Γ} (hx : orderOf x = 3) (hr : r ∈ Subgroup.zpowers x)
    (hr1 : r ≠ 1) : x ∈ Subgroup.zpowers r := by
  have hle : Subgroup.zpowers r ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hr
  have hdvd : Nat.card (Subgroup.zpowers r) ∣ 3 := by
    rw [← hx, ← Nat.card_zpowers x]
    exact Subgroup.card_dvd_of_le hle
  have hcard : Nat.card (Subgroup.zpowers r) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exfalso
      rw [Nat.card_zpowers, orderOf_eq_one_iff] at h
      exact hr1 h
    · exact h
  have heq : Subgroup.zpowers r = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, Nat.card_zpowers, hx])
  rw [heq]
  exact Subgroup.mem_zpowers x

end

section

variable {Ω : Type*} [Group Ω]

theorem eq_of_mem_zpowers_three {e y : Ω} (he : orderOf e = 3) (hy : y ∈ Subgroup.zpowers e) :
    y = 1 ∨ y = e ∨ y = e⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hmod : e ^ (k % 3) = e ^ k := by simpa [he] using zpow_mod_orderOf e k
  rw [← hmod]
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h <;> rw [h]
  · left; simp
  · right; left; simp
  · right; right
    apply eq_inv_of_mul_eq_one_left
    rw [← zpow_add_one]
    have h3 : e ^ 3 = 1 := he ▸ pow_orderOf_eq_one e
    exact_mod_cast h3

end

section

open Equiv Equiv.Perm Subgroup in
theorem card_centralizer_of_orderOf_eq_five {x : Perm (Fin 7)} (hx : orderOf x = 5) :
    Nat.card (centralizer ({x} : Set (Perm (Fin 7)))) = 10 := by
  have hcyc : x.IsCycle := isCycle_of_prime_order' (by rw [hx]; norm_num)
    (by rw [hx, Fintype.card_fin]; norm_num)
  have hsupp : x.supportFinset.card = 5 := by rw [← hcyc.orderOf, hx]
  rw [nat_card_centralizer, hcyc.cycleType, hsupp]
  simp [Fintype.card_fin]

open Subgroup in
theorem card_centralizer_subgroupOf_le_two {G : Type} [Group G] [Finite G] {L K : Subgroup G}
    {u : G} (hu : u ∈ L) (hu2 : orderOf u = 2) (hKL : K ≤ L)
    (hC : ∀ c ∈ L, (∀ k ∈ K, c * k = k * c) → c = 1 ∨ c = u) :
    Nat.card ↥(centralizer ((K.subgroupOf L : Subgroup ↥L) : Set ↥L)) ≤ 2 := by
  let u' : ↥L := ⟨u, hu⟩
  have hz2 : orderOf u' = 2 := by rw [Subgroup.orderOf_mk]; exact hu2
  have hxk : ∀ x : ↥L, (∀ k ∈ (K.subgroupOf L : Subgroup ↥L), k * x = x * k) →
      x ∈ zpowers u' := by
    intro x hx
    have h1 : ∀ k ∈ K, (x : G) * k = k * (x : G) := fun k hk =>
      (congrArg Subtype.val (hx ⟨k, hKL hk⟩ (mem_subgroupOf.2 hk))).symm
    rcases hC (x : G) x.2 h1 with h | h
    · rw [show x = 1 from Subtype.ext h]
      exact one_mem _
    · rw [show x = u' from Subtype.ext h]
      exact mem_zpowers u'
  calc Nat.card ↥(centralizer ((K.subgroupOf L : Subgroup ↥L) : Set ↥L))
      ≤ Nat.card ↥(zpowers u') := Subgroup.card_le_of_le fun x hx =>
        hxk x fun k hk => (mem_centralizer_iff.1 hx k hk)
    _ = 2 := by rw [Nat.card_zpowers, hz2]

theorem card_fix_modEq {T : Type} [Group T] [Finite T] (p : ℕ) [Fact p.Prime] (α : MulAut T)
    (m : ℕ) (hα : α ^ (p ^ m) = 1) (V : Subgroup T) (hV : ∀ v ∈ V, α v ∈ V) :
    Nat.card V ≡ Nat.card {v : V // α v = v} [MOD p] := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : Function.End V := fun d => ⟨α d, hV d d.2⟩
  have hf : ∀ k : ℕ, ∀ d : V, ((f ^ k) d : T) = (α ^ k) d := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [pow_succ, pow_succ]
      show ((f ^ k) (f d) : T) = (α ^ k) (α d)
      rw [ih]
  have hfp : f ^ p ^ m = 1 := by
    funext d
    apply Subtype.ext
    rw [hf, hα]
    rfl
  have := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := p) (n := m) hfp
  rw [Nat.card_eq_fintype_card]
  have h2 : Nat.card {d : V // α d = d} = Fintype.card f.fixedPoints := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun d => by
      show α d = d ↔ f d = d
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h)
  rw [h2]
  exact this

theorem card_le_mul_card_ker {H C : Type*} [Group H] [Group C] [Finite H] [IsCyclic C]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ h : H, h ^ p = 1) (α : H →* C) :
    Nat.card H ≤ p * Nat.card α.ker := by
  have hexpα : Monoid.exponent α.range ∣ p := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun y => ?_
    obtain ⟨x, rfl⟩ := α.rangeRestrict_surjective y
    rw [← map_pow, hexp x, map_one]
  rw [IsCyclic.exponent_eq_card] at hexpα
  have hsplit : Nat.card H = Nat.card α.range * Nat.card α.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup α.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange α).toEquiv]
  rw [hsplit]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hp.pos hexpα)

theorem card_modEq_fixed_prime {p : ℕ} [hp : Fact p.Prime] {α : Type*} [Finite α] (f : α → α)
    (hf : f^[p] = id) : Nat.card α ≡ Nat.card {a // f a = a} [MOD p] := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let g : Function.End α := f
  have h5 : g ^ p ^ 1 = (1 : Function.End α) := by
    rw [pow_one]
    funext a
    exact congrFun hf a
  have h := Equiv.Perm.card_fixedPoints_modEq (α := α) (f := g) (p := p) (n := 1) h5
  have e : Nat.card {a // f a = a} = Nat.card ↑(Function.fixedPoints g) :=
    Nat.card_congr (Equiv.refl _)
  rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

theorem card_orderOf_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) (d : ℕ) :
    Nat.card {x : A // orderOf x = d} = Nat.card {y : B // orderOf y = d} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show orderOf x = d ↔ orderOf (e x) = d
    rw [MulEquiv.orderOf_eq])

open scoped commutatorElement in
open Subgroup in
theorem card_zpowers_sup_center {p : ℕ} (hp : p.Prime) {D : Type*} [Group D] [Finite D]
    (hexp : ∀ x : D, x ^ p = 1) (hcZ : Nat.card (center D) = p) {w : D} (hw : w ∉ center D) :
    Nat.card ↥(zpowers w ⊔ center D) = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hw1 : w ≠ 1 := fun h => hw (h ▸ one_mem _)
  have hord : orderOf w = p := orderOf_eq_prime (hexp w) hw1
  have hzp : Nat.card (zpowers w) = p := by rw [Nat.card_zpowers, hord]
  have hrel : (center D).relIndex (zpowers w) = p := by
    have hdvd : (center D).relIndex (zpowers w) ∣ p := by
      rw [← hzp]
      exact Subgroup.index_dvd_card _
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · exact absurd ((Subgroup.relIndex_eq_one.1 h) (mem_zpowers w)) hw
    · exact h
  have h2 : (center D).relIndex (zpowers w ⊔ center D) = p := by
    rw [Subgroup.relIndex_sup_right, hrel]
  have h3 : ((center D).subgroupOf (zpowers w ⊔ center D)).index *
      Nat.card ((center D).subgroupOf (zpowers w ⊔ center D)) =
        Nat.card ↥(zpowers w ⊔ center D) := Subgroup.index_mul_card _
  have h4 : Nat.card ((center D).subgroupOf (zpowers w ⊔ center D)) = Nat.card (center D) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  rw [← h3, h4, hcZ]
  change (center D).relIndex (zpowers w ⊔ center D) * p = p ^ 2
  rw [h2]
  ring

theorem centralizer_singleton_eq_normalizer_zpowers {G : Type*} [Group G]
    {z : G} (hz : orderOf z = 2) :
    Subgroup.centralizer ({z} : Set G) =
      Subgroup.normalizer ((Subgroup.zpowers z : Subgroup G) : Set G) := by
  have hz1 : z ≠ 1 := fun h => by simp [h] at hz
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hg h
    have key : ∀ x ∈ Subgroup.zpowers z, g * x * g⁻¹ = x := by
      intro x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hc : Commute g (z ^ k) := (show Commute g z from hg).zpow_right k
      rw [hc.eq, mul_inv_cancel_right]
    have key' : ∀ x ∈ Subgroup.zpowers z, g⁻¹ * x * g = x := by
      intro x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hc : Commute g⁻¹ (z ^ k) := (show Commute g z from hg).inv_left.zpow_right k
      rw [hc.eq, inv_mul_cancel_right]
    constructor
    · intro hh
      rw [key h hh]
      exact hh
    · intro hh
      have h1 := key' _ hh
      have e : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      rw [e] at h1
      rw [h1]
      exact hh
  · intro hg
    have hmem : g * z * g⁻¹ ∈ Subgroup.zpowers z := (hg z).mp (Subgroup.mem_zpowers z)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk2 : z ^ k = 1 ∨ z ^ k = z := by
      rw [← zpow_mod_orderOf, hz]
      have : k % ((2 : ℕ) : ℤ) = 0 ∨ k % ((2 : ℕ) : ℤ) = 1 := by omega
      rcases this with h | h
      · left
        rw [h, zpow_zero]
      · right
        rw [h, zpow_one]
    rcases hk2 with h | h
    · exfalso
      rw [h] at hk
      apply hz1
      have h1 : g * z * g⁻¹ = 1 := hk.symm
      calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
        _ = 1 := by rw [h1]; group
    · rw [h] at hk
      calc g * z = (g * z * g⁻¹) * g := by group
        _ = z * g := by rw [← hk]

theorem centralizer_singleton_eq_of_mem_zpowers {G : Type*} [Group G] [Finite G] {t z : G}
    (hz : z ∈ Subgroup.zpowers t) (hzt : orderOf z = orderOf t) :
    Subgroup.centralizer ({z} : Set G) = Subgroup.centralizer ({t} : Set G) := by
  have hzp : Subgroup.zpowers z = Subgroup.zpowers t := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hz) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, hzt]
  have h1 : Subgroup.centralizer (Subgroup.zpowers z : Set G) =
      Subgroup.centralizer ({z} : Set G) := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  have h2 : Subgroup.centralizer (Subgroup.zpowers t : Set G) =
      Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  rw [← h1, ← h2, hzp]

theorem ciaOrder_dvd_two {p q : ℕ} (hq : 0 < q) (h : p ∣ q ^ 2 - 1) :
    orderOf ((q : ℕ) : ZMod p) ∣ 2 := by
  have h0 : (((q ^ 2 - 1 : ℕ)) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 h
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
  exact orderOf_dvd_of_pow_eq_one h0

lemma claim14_prime_card_subgroup_eq_closure_of_mem_ne_one
    {G : Type*} [Group G] [Finite G] (A : Subgroup G) {p : ℕ}
    (hp : Nat.Prime p) (hAcard : Nat.card A = p)
    {x : G} (hxA : x ∈ A) (hxne : x ≠ 1) :
    A = Subgroup.closure ({x} : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hAcard' : Nat.card A = p := hAcard
  apply le_antisymm
  · intro y hyA
    let xA : A := ⟨x, hxA⟩
    let yA : A := ⟨y, hyA⟩
    have hxA_ne : xA ≠ 1 := by
      intro h
      exact hxne (congrArg Subtype.val h)
    have hy_zpow : yA ∈ Subgroup.zpowers xA :=
      mem_zpowers_of_prime_card (G := A) hAcard' hxA_ne
    rcases Subgroup.mem_zpowers_iff.mp hy_zpow with ⟨n, hn⟩
    have hy_eq : x ^ n = y := by
      simpa [xA, yA] using congrArg Subtype.val hn
    have hx_closure : x ∈ Subgroup.closure ({x} : Set G) :=
      Subgroup.subset_closure (by simp)
    simpa [← hy_eq] using
      (Subgroup.closure ({x} : Set G)).zpow_mem hx_closure n
  · rw [← Subgroup.zpowers_eq_closure]
    exact Subgroup.zpowers_le.mpr hxA

theorem class_erase {G : Type} [Group G] {p n : ℕ} {D : Subgroup G} {I : Finset (Fin n)}
    (hp : p.Prime) (hDcard : Nat.card ↥D = p ^ 2)
    (hcard : Nat.card ↥D = p ^ (n - I.card + 1)) : ∃ k : Fin n, I = Finset.univ.erase k := by
  have hk2 : n - I.card + 1 = 2 := by
    have h1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_of_eq (hcard.symm.trans hDcard))
    have h2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_of_eq (hDcard.symm.trans hcard))
    omega
  have hIcard : I.card = n - 1 := by
    have hle : I.card ≤ n := by simpa using Finset.card_le_univ I
    omega
  have hkI : ∃ k : Fin n, k ∉ I := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card (s := Finset.univ) (t := I) fun t _ => h t
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨k, hk⟩ := hkI
  refine ⟨k, ?_⟩
  have hsub : I ⊆ Finset.univ.erase k := fun t ht =>
    Finset.mem_erase.mpr ⟨fun h => hk (h ▸ ht), Finset.mem_univ t⟩
  have hcard' : (Finset.univ.erase k).card ≤ I.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.eq_of_subset_of_card_le hsub hcard'

theorem comm_of_mem_normalizer_zpowers {H : Type*} [Group H] {u g : H}
    (hu : orderOf u = 2) (hg : g ∈ Subgroup.normalizer (Subgroup.zpowers u : Set H)) :
    g * u = u * g := by
  have h1 : g * u * g⁻¹ ∈ Subgroup.zpowers u :=
    (Subgroup.mem_normalizer_iff.1 hg u).1 (Subgroup.mem_zpowers u)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
  rw [← zpow_mod_orderOf, hu, Nat.cast_ofNat] at hk
  rcases Int.emod_two_eq_zero_or_one k with h0 | h0
  · rw [h0, zpow_zero] at hk
    have hu1 : u = 1 := by
      have := congrArg (fun x => g⁻¹ * x * g) hk
      simpa [mul_assoc] using this.symm
    rw [hu1, orderOf_one] at hu
    exact absurd hu (by norm_num)
  · rw [h0, zpow_one] at hk
    calc g * u = g * u * g⁻¹ * g := by group
      _ = u * g := by rw [← hk]

theorem comm_of_orderOf_two {G : Type} [Group G] {α β : G} (hα : orderOf α = 2)
    (hβ : orderOf β = 2) (hαβ : orderOf (α * β) = 2) : α * β = β * α := by
  have h1 : α * α = 1 := by rw [← pow_two, ← hα]; exact pow_orderOf_eq_one α
  have h2 : β * β = 1 := by rw [← pow_two, ← hβ]; exact pow_orderOf_eq_one β
  have h3 : (α * β) * (α * β) = 1 := by rw [← pow_two, ← hαβ]; exact pow_orderOf_eq_one _
  have hinvα : α⁻¹ = α := inv_eq_of_mul_eq_one_right h1
  have hinvβ : β⁻¹ = β := inv_eq_of_mul_eq_one_right h2
  have h4 : (α * β)⁻¹ = α * β := inv_eq_of_mul_eq_one_right h3
  rw [mul_inv_rev, hinvα, hinvβ] at h4
  exact h4.symm

theorem commute_of_orderOf_dvd_two {M : Type*} [Group M] {x y : M}
    (hx : x * x = 1) (hy : y * y = 1) (h : orderOf (x * y) ∣ 2) : x * y = y * x := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_two] at h
  have h1 := eq_inv_of_mul_eq_one_left h
  rwa [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy] at h1

theorem covbarsmall_zpowers {B : Type} [Group B] [Finite B] {Z : Subgroup B}
    (hZ : Nat.card Z = 3) : ∃ z : B, z ∈ Z ∧ orderOf z = 3 ∧ Subgroup.zpowers z = Z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := ↥Z) 3 (by simp [hZ])
  have hzo : orderOf (z : B) = 3 := by rw [Subgroup.orderOf_coe]; exact hz
  refine ⟨z, z.2, hzo, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 z.2)
    (le_of_eq ?_)⟩
  rw [hZ, Nat.card_zpowers, hzo]

theorem disjoint_of_ne_of_card_eq_prime
    {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    {L K : Subgroup G} (hLcard : Nat.card L = p)
    (hKcard : Nat.card K = p) (hne : L ≠ K) : Disjoint L K := by
  rw [disjoint_iff]
  let I : Subgroup G := L ⊓ K
  have hIleL : I ≤ L := inf_le_left
  let IL : Subgroup L := I.subgroupOf L
  let : Fact (Nat.Prime (Nat.card L)) :=
    ⟨hLcard ▸ (Fact.out : Nat.Prime p)⟩
  change I = ⊥
  rcases IL.eq_bot_or_eq_top_of_prime_card with hbot | htop
  · apply le_antisymm
    · intro x hxI
      let xL : L := ⟨x, hIleL hxI⟩
      have hxIL : xL ∈ IL := hxI
      rw [hbot] at hxIL
      exact Subgroup.mem_bot.mpr
        (congrArg Subtype.val (Subgroup.mem_bot.mp hxIL))
    · exact bot_le
  · exfalso
    apply hne
    have hLK : L ≤ K :=
      (Subgroup.subgroupOf_eq_top.mp htop).trans inf_le_right
    apply Subgroup.eq_of_le_of_card_ge hLK
    rw [hLcard, hKcard]

open Subgroup in
theorem eq_of_mem_zpowers_involution {X : Type} [Group X] {t y : X}
    (ht : orderOf t = 2) (hy : y ∈ zpowers t) (hyo : orderOf y = 2) : y = t := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
  rw [← zpow_mod_orderOf, ht] at hyo ⊢
  simp only [Nat.cast_ofNat] at hyo ⊢
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h, zpow_zero, orderOf_one] at hyo
    exact absurd hyo (by norm_num)
  · rw [h, zpow_one]

theorem eq_of_orderOf_eq_two_of_isCyclic_subgroup {G : Type*} [Group G] {K : Subgroup G}
    [Finite K] (hK : IsCyclic K) {x y : G} (hx : x ∈ K) (hy : y ∈ K)
    (hx2 : orderOf x = 2) (hy2 : orderOf y = 2) : x = y := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have h2 : 2 ∣ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← hx2]
    exact Subgroup.orderOf_dvd_natCard K hx
  have h := IsCyclic.card_orderOf_eq_totient (α := K) h2
  rw [Nat.totient_two] at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hxa : (⟨x, hx⟩ : K) ∈ ({a} : Finset K) :=
    ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Subgroup.orderOf_mk]⟩
  have hya : (⟨y, hy⟩ : K) ∈ ({a} : Finset K) :=
    ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Subgroup.orderOf_mk]⟩
  rw [Finset.mem_singleton] at hxa hya
  exact congrArg Subtype.val (hxa.trans hya.symm)

open Subgroup in
lemma eq_or_eq_inv_of_mem_zpowers_of_orderOf {X : Type*} [Group X] {x y : X}
    (hx : orderOf x = 3) (hy : y ∈ zpowers x) (hyo : orderOf y = 3) : y = x ∨ y = x⁻¹ := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hy
  have hx3 : x ^ 3 = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hk : x ^ k = x ^ (k % 3) := by
    rw [← zpow_mod_orderOf, hx]; rfl
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [hk, h0, zpow_zero, orderOf_one] at hyo
    exact absurd hyo (by norm_num)
  · left; rw [hk, h1, zpow_one]
  · right
    rw [hk, h2]
    have : x ^ (2 : ℤ) * x = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← pow_succ]
      exact hx3
    exact eq_inv_of_mul_eq_one_left this

lemma eq_or_eq_of_relIndex_eq_prime {G : Type*} [Group G] {A B C : Subgroup G}
    {p : ℕ} (hp : p.Prime) (hAB : A ≤ B) (hBC : B ≤ C) (hAC : A.relIndex C = p) :
    B = A ∨ B = C := by
  have h := Subgroup.relIndex_mul_relIndex (H := A) (K := B) (L := C) hAB hBC
  rw [hAC] at h
  have hdvd : A.relIndex B ∣ p := ⟨B.relIndex C, h.symm⟩
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · left
    exact le_antisymm (Subgroup.relIndex_eq_one.mp h1) hAB
  · right
    rw [h1] at h
    have h2 : B.relIndex C = 1 := by
      have hh : p * B.relIndex C = p * 1 := by rw [h, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hp.pos hh
    exact le_antisymm hBC (Subgroup.relIndex_eq_one.mp h2)

theorem exists_fin4_zpow {G : Type*} [Group G] {x : G} (hx : orderOf x = 4)
    (a : ℤ) : ∃ a' : Fin 4, x ^ a = x ^ a'.val := by
  have h1 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
  have h2 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
  refine ⟨⟨(a % 4).toNat, (Int.toNat_lt h1).2 h2⟩, ?_⟩
  rw [← zpow_mod_orderOf x a, hx]
  rw [← zpow_natCast x ((a % 4).toNat), Int.toNat_of_nonneg h1]
  rfl

theorem exists_fixed_orderOf_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (φ : MulAut G) (hφ : φ ^ p = 1) (hdvd : p ∣ Nat.card G) :
    ∃ g : G, orderOf g = p ∧ φ g = g := by
  classical
  have := Fintype.ofFinite G
  let σ : Equiv.Perm G := MulAut.toPerm G φ
  have hσ : σ ^ p ^ 1 = 1 := by
    rw [pow_one]
    have : σ ^ p = MulAut.toPerm G (φ ^ p) := (map_pow (MulAut.toPerm G) φ p).symm
    rw [this, hφ, map_one]
  have hmod := Equiv.Perm.card_compl_supportFinset_modEq hσ
  let H : Subgroup G := MonoidHom.eqLocus (φ : G →* G) (MonoidHom.id G)
  have hHcard : Nat.card H = (Equiv.Perm.supportFinset σ)ᶜ.card := by
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_congr ?_).trans (Fintype.card_coe _)
    refine Equiv.subtypeEquivRight fun g => ?_
    rw [Finset.mem_compl, Equiv.Perm.mem_supportFinset_iff, not_not]
    exact Iff.rfl
  have hdvdH : p ∣ Nat.card H := by
    have h1 : Nat.card H ≡ Nat.card G [MOD p] := by
      rw [hHcard, Nat.card_eq_fintype_card]
      exact hmod
    exact (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 hdvd)))
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := H) p hdvdH
  refine ⟨(g : G), ?_, g.2⟩
  rw [← hg]
  exact Subgroup.orderOf_coe g

open scoped BigOperators in
theorem exists_multiple_card_pow_eq_self_pf45
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) (g : L)
    (hcop : Nat.Coprime (orderOf g) (Nat.card K)) :
    ∃ n : ℕ, Nat.card K ∣ n ∧ g ^ n = g := by
  rcases exists_pow_eq_self_of_coprime (x := g) (n := Nat.card K) hcop.symm with
    ⟨m, hm⟩
  refine ⟨Nat.card K * m, ⟨m, rfl⟩, ?_⟩
  simpa [pow_mul] using hm

theorem exists_odd_preimage_of_surjective {A B : Type*} [Group A] [Group B] [Finite A] {f : A →* B}
    (hf : Function.Surjective f) {g : B} (hg : Odd (orderOf g)) :
    ∃ a : A, f a = g ∧ Odd (orderOf a) := by
  obtain ⟨q, rfl⟩ := hf g
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos q).ne'
  have hr : orderOf (q ^ 2 ^ k) = m := by
    rw [orderOf_pow_of_dvd (by positivity) (by rw [hkm]; exact dvd_mul_right _ _), hkm,
      Nat.mul_div_cancel_left _ (by positivity)]
  have hcop : (2 ^ k).Coprime (orderOf (f q)) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hg.not_two_dvd_nat)
  obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(q ^ 2 ^ k) ^ t, by rw [map_pow, map_pow, ht], ?_⟩
  have hdvd : orderOf ((q ^ 2 ^ k) ^ t) ∣ m := hr ▸ orderOf_pow_dvd t
  exact hm.of_dvd_nat hdvd

theorem exists_orderOf_eq_of_dvd_natCard {H : Type*} [Group H] [Finite H] [IsCyclic H] {N : ℕ}
    (hN : N ∣ Nat.card H) : ∃ g : H, orderOf g = N := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  exact ⟨g ^ (orderOf g / N), orderOf_pow_orderOf_div (by rw [hg]; exact Nat.card_pos.ne')
    (by rw [hg]; exact hN)⟩

theorem exists_orderOf_three_of_card {G : Type} [Group G] [Finite G]
    {A : Subgroup G} (hcard : Nat.card A = 3) : ∃ a ∈ A, orderOf a = 3 := by
  have hdvd : 3 ∣ Nat.card ↥A := by rw [hcard]
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := ↥A) 3 (hp := ⟨Nat.prime_three⟩) hdvd
  exact ⟨(a : G), a.2, by rw [Subgroup.orderOf_coe, ha]⟩

theorem exists_pow_orderOf_three_l28 {K : Type*} [Group K] {t : K} (ht : t ^ 9 = 1)
    (ht1 : t ≠ 1) : ∃ n : ℕ, orderOf (t ^ n) = 3 ∧ t ^ n ≠ 1 := by
  have hdvd : orderOf t ∣ 3 ^ 2 := orderOf_dvd_of_pow_eq_one (by simpa using ht)
  obtain ⟨i, hi, hti⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  interval_cases i
  · exact absurd (orderOf_eq_one_iff.mp (by simpa using hti)) ht1
  · refine ⟨1, by simpa using hti, by simpa using ht1⟩
  · refine ⟨3, ?_, ?_⟩
    · rw [orderOf_pow' t (by norm_num), hti]
      norm_num
    · intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hti] at this
      norm_num at this

theorem exists_ppart {M N : Type*} [Group M] [Finite M] [Group N] (f : M →* N) {p : ℕ}
    (hp : p.Prime) {m : M} {s : ℕ} (hs : f m ^ (p ^ s) = 1) :
    ∃ g ∈ Subgroup.zpowers m, (∃ e : ℕ, g ^ (p ^ e) = 1) ∧ f g = f m := by
  have hn : orderOf m ≠ 0 := (orderOf_pos m).ne'
  obtain ⟨e, b, hpb, hnb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hcop : Nat.Coprime b (p ^ s) :=
    Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb).symm
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 0 1
  refine ⟨m ^ k, Subgroup.pow_mem _ (Subgroup.mem_zpowers m) k, ⟨e, ?_⟩, ?_⟩
  · have hb : b ∣ k := (Nat.modEq_zero_iff_dvd.mp hk1)
    obtain ⟨c, hc⟩ := hb
    rw [← pow_mul, hc]
    have : m ^ (b * c * p ^ e) = (m ^ (orderOf m)) ^ c := by
      rw [← pow_mul]
      congr 1
      rw [hnb]; ring
    rw [this, pow_orderOf_eq_one, one_pow]
  · rw [map_pow]
    have h1 : orderOf (f m) ∣ p ^ s := orderOf_dvd_of_pow_eq_one hs
    have h2 : k ≡ 1 [MOD orderOf (f m)] := Nat.ModEq.of_dvd h1 hk2
    have := (pow_eq_pow_iff_modEq (x := f m) (n := k) (m := 1)).mpr h2
    rw [this, pow_one]

theorem f2_exists_elt {Q : Type} [Group Q] [Finite Q] (J : Subgroup Q) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Nat.card J) : ∃ s ∈ J, orderOf s = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  exact ⟨x, x.2, by rwa [Subgroup.orderOf_coe]⟩

theorem false_of_conj_eq_inv {X : Type} [Group X] (N : Subgroup (MulAut X))
    {θ μ : MulAut X} {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hθr : orderOf θ = r)
    (hμ : μ * θ * μ⁻¹ = θ⁻¹) (hN : μ * θ * μ⁻¹ * θ⁻¹ ∈ N) (hθN : θ ∉ N) : False := by
  rw [hμ] at hN
  obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
  have hordg : orderOf (θ⁻¹) = r := by rw [orderOf_inv, hθr]
  have hpow : (θ⁻¹) = ((θ⁻¹) ^ 2) ^ (k + 1) := by
    have h1 : 2 * (k + 1) = orderOf (θ⁻¹) + 1 := by omega
    rw [← pow_mul, h1, pow_succ, pow_orderOf_eq_one, one_mul]
  have hmem : (θ⁻¹) ∈ N := by
    rw [hpow]
    exact N.pow_mem (by simpa [pow_two] using hN) (k + 1)
  exact hθN (by simpa using N.inv_mem hmem)

theorem ff_odd_orderOf_of_pow_three {G : Type} [Group G] {g : G} (h : g ^ 3 = 1) :
    Odd (orderOf g) := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h) with h1 | h3
  · rw [h1]; exact odd_one
  · rw [h3]; decide

open MulAction Subgroup in
set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem finite_of_natCard_eq_prime_pow {Q : Type*} (hp : p.Prime) (hQ : Nat.card Q = p ^ a) :
    Finite Q :=
  Nat.finite_of_card_ne_zero (by rw [hQ]; exact pow_ne_zero _ hp.pos.ne')

theorem frattini_eq_top_of_odd {X : Type*} [Group X] [Finite X]
    (hX : commutator X = ⊤) (Q : Subgroup X) (hQ : ∀ s : X, Odd (orderOf s) → s ∈ Q) :
    Q = ⊤ := by
  have hconj : ∀ (g : X), ∀ x ∈ Subgroup.closure {s : X | Odd (orderOf s)},
      g * x * g⁻¹ ∈ Subgroup.closure {s : X | Odd (orderOf s)} := by
    intro g x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      refine Subgroup.subset_closure ?_
      have h : orderOf x = orderOf (g * x * g⁻¹) :=
        SemiconjBy.orderOf_eq g (x := x) (y := g * x * g⁻¹) (by simp [SemiconjBy])
      change Odd (orderOf (g * x * g⁻¹))
      rw [← h]
      exact hx
    | one => simp
    | mul x y _ _ hx hy => simpa [mul_assoc] using Subgroup.mul_mem _ hx hy
    | inv x _ hx => simpa [mul_assoc] using Subgroup.inv_mem _ hx
  have hKnormal : (Subgroup.closure {s : X | Odd (orderOf s)}).Normal :=
    ⟨fun n hn g => hconj g n hn⟩
  set K : Subgroup X := Subgroup.closure {s : X | Odd (orderOf s)}
  have hKQ : K ≤ Q := (Subgroup.closure_le Q).2 fun s hs => hQ s hs
  have h2 : IsPGroup 2 (X ⧸ K) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
    refine ⟨k, ?_⟩
    have hxk : x ^ (2 ^ k) ∈ K := by
      refine Subgroup.subset_closure ?_
      change Odd (orderOf (x ^ (2 ^ k)))
      rw [orderOf_pow_of_dvd (by positivity) ⟨m, hkm⟩, hkm]
      simpa [Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] using hm
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 hxk
  have : Group.IsNilpotent (X ⧸ K) := h2.isNilpotent
  have hsurj : Function.Surjective (QuotientGroup.mk' K) := QuotientGroup.mk'_surjective K
  have hperf : commutator (X ⧸ K) = ⊤ := by
    have h1 : Subgroup.map (QuotientGroup.mk' K) (commutator X) = commutator (X ⧸ K) := by
      simp only [commutator_def]
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hsurj]
    rw [← h1, hX, Subgroup.map_top_of_surjective _ hsurj]
  have : Subsingleton (X ⧸ K) := by
    by_contra h
    have : Nontrivial (X ⧸ K) := not_subsingleton_iff_nontrivial.1 h
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (X ⧸ K)).ne hperf
  have hKtop : K = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    exact (QuotientGroup.eq_one_iff x).1 (Subsingleton.elim _ _)
  exact top_le_iff.1 (hKtop ▸ hKQ)

theorem hcong_of' (p : ℕ) (key : ∀ c ∈ Nat.divisors 64, c % p = 64 % p → c = 64) :
    ∀ c : ℕ, c ∣ 64 → Nat.ModEq p 64 c → c = 64 := by
  intro c hc hmod
  exact key c (Nat.mem_divisors.2 ⟨hc, by norm_num⟩) hmod.symm

theorem index_ne_prime_of_commutator_eq_top {X : Type*} [Group X] (hX : commutator X = ⊤) (H : Subgroup X)
    [hH : H.Normal] {p : ℕ} (hp : p.Prime) : H.index ≠ p := by
  intro hidx
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic (X ⧸ H) := isCyclic_of_prime_card (p := p) (by
    rw [← Subgroup.index_eq_card, hidx])
  have hle : commutator X ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_commute]
    exact mul_comm' _ _
  rw [hX, top_le_iff] at hle
  rw [hle, Subgroup.index_top] at hidx
  exact hp.one_lt.ne hidx

theorem inf_eq_bot_of_natCard_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {Z W : Subgroup G} (hZ : Nat.card Z = p) (h : ¬ Z ≤ W) : Z ⊓ W = ⊥ := by
  have hdvd : Nat.card ↥(Z ⊓ W) ∣ Nat.card Z := Subgroup.card_dvd_of_le inf_le_left
  rw [hZ] at hdvd
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    apply h
    have : Z ⊓ W = Z := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h1, hZ])
    rw [← this]
    exact inf_le_right

open scoped Pointwise in
/-- `Y ∩ K = 1` for an order-`p` subgroup `Y ≤ A` with `Y ≠ P0`. -/
lemma inter_eq_bot_of_le_A_of_ne_P0
    {G : Type u} [Group G] [Finite G]
    {K P0 A Y : Subgroup G} {p : ℕ}
    (hA_inter_K : A ⊓ K = P0) (hYleA : Y ≤ A) (hYneP0 : Y ≠ P0)
    (hYcard : Nat.card Y = p) (hP0card : Nat.card P0 = p) (hp : p.Prime) :
    Y ⊓ K = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  have hyP0 : y ∈ P0 := by
    have hyAK : y ∈ A ⊓ K := ⟨hYleA hy.1, hy.2⟩
    rwa [hA_inter_K] at hyAK
  have hYinterP0 : Y ⊓ P0 = ⊥ := by
    have hYne : Y ≠ ⊥ := by
      intro hbot
      have hc : Nat.card Y = 1 := by rw [hbot]; simp
      have hp2 : 2 ≤ p := hp.two_le
      omega
    apply le_bot_iff.mp
    intro y hyYP0
    by_cases hy1 : y = 1
    · rw [hy1]
      exact Subgroup.mem_bot.mpr rfl
    · exfalso
      have hdiv : Nat.card (↥(Y ⊓ P0)) ∣ p := by
        simpa [hYcard] using (Subgroup.card_dvd_of_le (inf_le_left : Y ⊓ P0 ≤ Y))
      have hne1 : Nat.card (↥(Y ⊓ P0)) ≠ 1 := by
        intro h1
        have hbot : Y ⊓ P0 = ⊥ := (Subgroup.eq_bot_iff_card (H := Y ⊓ P0)).mpr h1
        have hmem : y ∈ Y ⊓ P0 := ⟨hyYP0.1, hyYP0.2⟩
        have hmem' : y ∈ (⊥ : Subgroup G) := by rwa [hbot] at hmem
        exact hy1 (Subgroup.mem_bot.mp hmem')
      rcases (Nat.dvd_prime hp).mp hdiv with h1 | hp'
      · exact hne1 h1
      · have hEq : Y ⊓ P0 = Y := by
          apply Subgroup.eq_of_le_of_card_ge inf_le_left (le_of_eq _)
          rw [hYcard]
          exact hp'.symm
        have hYleP0 : Y ≤ P0 := by
          intro y hy
          have hy' : y ∈ Y ⊓ P0 := by rwa [← hEq] at hy
          exact hy'.2
        have hYeq : Y = P0 := by
          apply Subgroup.eq_of_le_of_card_ge hYleP0 (le_of_eq _)
          rw [hYcard]
          exact hP0card
        exact hYneP0 hYeq
  have hyYP0 : y ∈ Y ⊓ P0 := ⟨hy.1, hyP0⟩
  have hbot : y ∈ (⊥ : Subgroup G) := by rwa [hYinterP0] at hyYP0
  exact Subgroup.mem_bot.mp hbot

theorem isCyclic_of_card_lt_sq {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : ∀ x : G, x ^ p = 1) (hc : Nat.card G < p ^ 2) : IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (fun x => ⟨1, by rw [pow_one]; exact hG x⟩ : IsPGroup p G)
  have hk1 : k ≤ 1 := by
    by_contra h
    rw [hk] at hc
    exact absurd hc (not_lt.2 (Nat.pow_le_pow_right hp.pos (by omega)))
  exact isCyclic_of_card_dvd_prime (p := p)
    (by rw [hk]; exact (pow_dvd_pow p hk1).trans (pow_one p).dvd)

theorem l34g_exists_odd_lift {A C : Type} [Group A] [Group C] [Finite A] (φ : A →* C)
    (hφ : Function.Surjective φ) {c : C} (hc : Odd (orderOf c)) :
    ∃ a : A, φ a = c ∧ Odd (orderOf a) := by
  classical
  obtain ⟨d, hd⟩ := hφ c
  have hd0 : orderOf d ≠ 0 := (orderOf_pos d).ne'
  obtain ⟨s, m, hm_odd, hs⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hd'pow : (d ^ (2 ^ s)) ^ m = 1 := by
    rw [← pow_mul, ← hs, pow_orderOf_eq_one]
  have hd'odd : Odd (orderOf (d ^ (2 ^ s))) :=
    hm_odd.of_dvd_nat (orderOf_dvd_of_pow_eq_one hd'pow)
  have hcop : Nat.Coprime (2 ^ s) (orderOf c) :=
    (Nat.coprime_two_left.mpr hc).pow_left s
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(d ^ (2 ^ s)) ^ k, ?_, ?_⟩
  · rw [map_pow, map_pow, hd, hk]
  · exact hd'odd.of_dvd_nat (orderOf_pow_dvd k)

theorem le_card_center_of_exponent {D : Type*} [Group D] [Finite D] [Nontrivial D] (q : ℕ)
    [Fact q.Prime] (hexp : ∀ d : D, d ^ q = 1) : q ≤ Nat.card (Subgroup.center D) := by
  have hpg : IsPGroup q D := fun d => ⟨1, by simpa using hexp d⟩
  have : Nontrivial (Subgroup.center D) := hpg.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center D)
  have hzq : z ^ q = 1 := Subtype.ext (by simpa using hexp z)
  have hord : orderOf z = q :=
    (Nat.dvd_prime Fact.out).1 (orderOf_dvd_of_pow_eq_one hzq) |>.resolve_left
      (fun h => hz (orderOf_eq_one_iff.mp h))
  have hdvd := Subgroup.orderOf_dvd_natCard (Subgroup.center D) z.2
  rw [Subgroup.orderOf_coe, hord] at hdvd
  exact Nat.le_of_dvd Nat.card_pos hdvd

theorem le_of_relIndex_prime {G : Type*} [Group G] {T C N : Subgroup G} (hTC : T ≤ C)
    (hCN : C ≤ N) (hprime : (T.relIndex N).Prime) {x : G} (hxC : x ∈ C) (hxT : x ∉ T) :
    N ≤ C := by
  have hmul : T.relIndex C * C.relIndex N = T.relIndex N :=
    Subgroup.relIndex_mul_relIndex T C N hTC hCN
  rcases Nat.prime_mul_iff.mp (hmul ▸ hprime) with ⟨_, hC1⟩ | ⟨_, hT1⟩
  · exact Subgroup.relIndex_eq_one.mp hC1
  · exact absurd (Subgroup.relIndex_eq_one.mp hT1 hxC) hxT

open Subgroup in
theorem le_zpowers_of_cyclic_of_exponent_three {K : Type} [Group K] [Finite K]
    (hc : IsCyclic K) (hexp : ∀ w : K, w ^ 3 = 1) {z : K} (hz3 : orderOf z = 3) :
    ∀ w : K, w ∈ zpowers z := by
  have := hc
  have hdvd : Nat.card K ∣ 3 := by
    rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one hexp
  have hle : Nat.card K ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hz : Nat.card (zpowers z) = 3 := by rw [Nat.card_zpowers, hz3]
  have hz' : Nat.card (zpowers z) ≤ Nat.card K := Subgroup.card_le_card_group _
  intro w
  rw [Subgroup.eq_top_of_card_eq (zpowers z) (by omega)]
  exact Subgroup.mem_top w

theorem map_eq_one_of_pow_eq_one_of_not_dvd {W Q : Type*} [Group W] [Group Q] (θ : W →* Q) {p : ℕ}
    (hp : p.Prime) (hpQ : ¬ p ∣ Nat.card Q) {g : W} (hg : g ^ p = 1) : θ g = 1 := by
  have hpow : θ g ^ p = 1 := by rw [← map_pow, hg, map_one]
  rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact orderOf_eq_one_iff.1 h
  · exact absurd (h ▸ orderOf_dvd_natCard (θ g)) hpQ

theorem mem_of_card_sq_of_central {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : Nat.card G = p ^ 3) {z : G} (hz : z ∈ Subgroup.center G)
    (hnc : ¬ ∀ a b : G, a * b = b * a) {R : Subgroup G} (hR : Nat.card R = p ^ 2) : z ∈ R := by
  by_contra hzR
  have hRc : ∀ a b : R, a * b = b * a := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hR).is_comm.comm
  set H : Subgroup G := Subgroup.closure ((R : Set G) ∪ {z}) with hH
  have hRH : R ≤ H := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hzH : z ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have hHc : IsMulCommutative ↥H := by
    refine Subgroup.isMulCommutative_closure ?_
    intro u hu v hv _
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact congrArg Subtype.val (hRc ⟨u, hu⟩ ⟨v, hv⟩)
    · rw [Set.mem_singleton_iff] at hv
      subst hv
      exact Subgroup.mem_center_iff.1 hz u
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      exact (Subgroup.mem_center_iff.1 hz v).symm
    · rw [Set.mem_singleton_iff] at hu hv
      subst hu
      subst hv
      exact absurd rfl ‹_›
  have hdvd1 : p ^ 2 ∣ Nat.card H := hR ▸ Subgroup.card_dvd_of_le hRH
  have hdvd2 : Nat.card H ∣ p ^ 3 := hG ▸ Subgroup.card_subgroup_dvd_card H
  have hne : Nat.card H ≠ p ^ 2 := by
    intro h
    have : R = H := Subgroup.eq_of_le_of_card_ge hRH (by rw [h, hR])
    exact hzR (this ▸ hzH)
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd2
  have hp2 : 2 ≤ k := by
    have h1 : p ^ 2 ∣ p ^ k := hk' ▸ hdvd1
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 h1
  have hk3 : k = 3 := by
    interval_cases k
    · exact absurd hk' hne
    · rfl
  have hHtop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hk', hk3, hG])
  apply hnc
  intro a b
  have ha : a ∈ H := hHtop ▸ Subgroup.mem_top a
  have hb : b ∈ H := hHtop ▸ Subgroup.mem_top b
  exact congrArg Subtype.val (hHc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

theorem mem_of_orderOf_prime_of_normal {L : Type*} [Group L] [Finite L] {p : ℕ} (hp : p.Prime)
    (hp2 : ¬ p ^ 2 ∣ Nat.card L) (R : Subgroup L) [R.Normal] (hR : p ∣ Nat.card R) {y : L}
    (hy : orderOf y = p) : y ∈ R := by
  have hcard : Nat.card L = Nat.card R * Nat.card (L ⧸ R) := by
    rw [mul_comm]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup R
  have hq : ¬ p ∣ Nat.card (L ⧸ R) := fun h => hp2 (by
    rw [hcard, pow_two]
    exact Nat.mul_dvd_mul hR h)
  have h1 : orderOf (QuotientGroup.mk y : L ⧸ R) ∣ p :=
    hy ▸ orderOf_map_dvd (QuotientGroup.mk' R) y
  have h2 : orderOf (QuotientGroup.mk y : L ⧸ R) ∣ Nat.card (L ⧸ R) := orderOf_dvd_natCard _
  rcases (Nat.dvd_prime hp).1 h1 with h | h
  · rwa [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h
  · exact absurd (h ▸ h2) hq

theorem mem_of_pPrime {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]
    {X Y : Subgroup H} (hXY : X ≤ Y) (hXn : (X.subgroupOf Y).Normal)
    (hp : ∀ y ∈ Y, ∃ a ∈ X, ∃ k : ℕ, (a⁻¹ * y) ^ (p ^ k) = 1) {y : H} (hy : y ∈ Y)
    (hy' : ¬ p ∣ orderOf y) : y ∈ X := by
  obtain ⟨a, ha, k, hk⟩ := hp y hy
  set Xy : Subgroup Y := X.subgroupOf Y
  have hry : a⁻¹ * y ∈ Y := mul_mem (inv_mem (hXY ha)) hy
  have hmk : QuotientGroup.mk (s := Xy) ⟨y, hy⟩ = QuotientGroup.mk (s := Xy) ⟨a⁻¹ * y, hry⟩ := by
    rw [QuotientGroup.eq]
    show (⟨y, hy⟩ : Y)⁻¹ * ⟨a⁻¹ * y, hry⟩ ∈ Xy
    rw [Subgroup.mem_subgroupOf]
    have : y⁻¹ * (a⁻¹ * y) = y⁻¹ * a⁻¹ * y := by group
    show y⁻¹ * (a⁻¹ * y) ∈ X
    rw [this]
    have hconj := hXn.conj_mem (⟨a⁻¹, inv_mem (hXY ha)⟩ : Y)
      (Subgroup.mem_subgroupOf.mpr (inv_mem ha)) (⟨y⁻¹, inv_mem hy⟩ : Y)
    have := Subgroup.mem_subgroupOf.mp hconj
    simpa using this
  have h1 : orderOf (QuotientGroup.mk (s := Xy) ⟨y, hy⟩) ∣ p ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hmk, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have : (⟨a⁻¹ * y, hry⟩ : Y) ^ (p ^ k) = 1 := by
      apply Subtype.ext; simpa using hk
    rw [this]; exact one_mem _
  have h2 : orderOf (QuotientGroup.mk (s := Xy) ⟨y, hy⟩) ∣ orderOf y := by
    have := orderOf_map_dvd (QuotientGroup.mk' Xy) (⟨y, hy⟩ : Y)
    rw [Subgroup.orderOf_mk] at this
    exact this
  have hcop : Nat.Coprime (orderOf y) (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hy').symm
  have h3 : orderOf (QuotientGroup.mk (s := Xy) ⟨y, hy⟩) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop h2 h1
  rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h3
  exact Subgroup.mem_subgroupOf.mp h3

theorem mem_of_pow_mem_of_coprime_orderOf {G : Type*} [Group G] {S : Subgroup G} {x : G} {n : ℕ}
    (hn : Nat.Coprime n (orderOf x)) (hx : x ^ n ∈ S) : x ∈ S := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hn
  rw [← hm]
  exact pow_mem hx m

theorem mem_zpowers_cube_of_two_element {M : Type*} [Group M] {n : M} {k : ℕ}
    (hk : orderOf n = 2 ^ k) : n ∈ Subgroup.zpowers (n ^ 3) := by
  rw [mem_zpowers_pow_iff, hk]
  exact Nat.Coprime.pow_right k (by norm_num)

theorem mem_zpowers_of_odd_mul {Y : Type} [Group Y] [Finite Y] {a u : Y}
    (hcomm : a * u = u * a) (hu : ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (hodd : Odd (orderOf (a * u))) : u ∈ Subgroup.zpowers a := by
  obtain ⟨n, hn⟩ := hu
  set m : ℕ := orderOf (a * u) with hm
  have hmu : (a * u) ^ m = 1 := pow_orderOf_eq_one _
  have hc : Commute a u := hcomm
  rw [hc.mul_pow] at hmu
  have hum : u ^ m = (a ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hmu
  have hord : orderOf u ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  have hcop : Nat.Coprime (orderOf u) m :=
    Nat.Coprime.coprime_dvd_left hord (Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hodd))
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := u) (n := m) hcop.symm
  rw [← hk, hum, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) _

open Subgroup in
theorem mem_zpowers_of_orderOf_dvd {C : Type*} [Group C] [Finite C] [IsCyclic C] {x y : C}
    (h : orderOf x ∣ orderOf y) : x ∈ zpowers y := by
  have hle : zpowers x ≤ zpowers y := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers]
    exact h
  exact hle (mem_zpowers x)

theorem mem_zpowers_of_pow_eq_one_of_prime {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] {p : ℕ}
    (hp : p.Prime) {w z : Q} (hwp : w ^ p = 1) (hw1 : w ≠ 1) (hzp : z ^ p = 1) :
    z ∈ Subgroup.zpowers w := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hz1 : z = 1
  · rw [hz1]
    exact Subgroup.one_mem _
  have hw := orderOf_eq_prime hwp hw1
  have hz := orderOf_eq_prime hzp hz1
  have : Subgroup.zpowers z = Subgroup.zpowers w :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hw, hz])
  rw [← this]
  exact Subgroup.mem_zpowers z

theorem mem_zpowers_of_supported {p n : ℕ} (hp : p.Prime)
    {u w : Fin n → Multiplicative (ZMod p)} (i0 : Fin n)
    (hu : ∀ i, i ≠ i0 → u i = 1) (hw : ∀ i, i ≠ i0 → w i = 1)
    (hui : u i0 ≠ 1) : w ∈ Subgroup.zpowers u := by
  have : Fact p.Prime := ⟨hp⟩
  have hA : (u i0).toAdd ≠ 0 := fun h => hui (toAdd_eq_zero.mp h)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (u i0) ^ c = w i0 := by
    refine ⟨(((w i0).toAdd / (u i0).toAdd).val), ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ (w i0).toAdd hA
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(c : ℤ), ?_⟩
  rw [zpow_natCast]
  funext i
  rw [Pi.pow_apply]
  by_cases hi : i = i0
  · subst hi; exact hc
  · rw [hu i hi, hw i hi, one_pow]

theorem mul_center_ne_one_of_not_conj {G : Type} [Group G] {a z : G}
    (hz2 : orderOf z = 2) (h : ¬ IsConj a z) : a * z ≠ 1 := by
  intro h1
  have hzz : z * z = 1 := by rw [← pow_two, ← hz2]; exact pow_orderOf_eq_one z
  have hza : z⁻¹ = z := inv_eq_of_mul_eq_one_right hzz
  have haz : a = z⁻¹ := by rw [← inv_inv a, inv_eq_of_mul_eq_one_right h1]
  exact h (by simpa [haz, hza] using IsConj.refl z)

/-- Two subgroups with disjoint prime divisors have coprime orders. -/
theorem natCard_coprime_of_primeDivisors_compl
    {G : Type u} [Group G] [Finite G] (K L : Subgroup G) (π : Set ℕ)
    (hKπ : ∀ q : ℕ, q ∈ (Nat.card (↥K)).primeFactors → q ∈ π)
    (hLπ : ∀ q : ℕ, q ∈ (Nat.card (↥L)).primeFactors → q ∈ πᶜ) :
    Nat.Coprime (Nat.card (↥K)) (Nat.card (↥L)) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  apply le_antisymm
  · by_contra hnot
    have hgt : 1 < (Nat.card (↥K)).gcd (Nat.card (↥L)) := by
      have hpos : 0 < (Nat.card (↥K)).gcd (Nat.card (↥L)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.card_pos (α := K))
      omega
    rcases Nat.exists_prime_and_dvd (by omega : (Nat.card (↥K)).gcd (Nat.card (↥L)) ≠ 1) with
      ⟨p, hp, hpdvd⟩
    have hpK : p ∣ Nat.card (↥K) := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpL : p ∣ Nat.card (↥L) := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpK' : p ∈ (Nat.card (↥K)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpK, Nat.card_pos.ne'⟩
    have hpL' : p ∈ (Nat.card (↥L)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpL, Nat.card_pos.ne'⟩
    exact hLπ p hpL' (hKπ p hpK')
  · have hpos : 0 < (Nat.card (↥K)).gcd (Nat.card (↥L)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.card_pos (α := K))
    omega

theorem ne_bot_of_natCard_eq_prime {G : Type*} [Group G] {r : ℕ} (hr : r.Prime)
    {T : Subgroup G} (h : Nat.card T = r) : T ≠ ⊥ := by
  intro hb
  rw [hb, Subgroup.card_bot] at h
  exact hr.one_lt.ne h

lemma o5a_odd_orderOf_of_pow_prime {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {x : G} (hx : x ^ p = 1) : Odd (orderOf x) := by
  have hdvd : orderOf x ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hx
  rcases hp.eq_one_or_self_of_dvd (orderOf x) hdvd with h1 | hp'
  · rw [h1]; exact odd_one
  · rw [hp']; exact hp.odd_of_ne_two hp2

theorem odd_index_of_two_elements {Γ : Type*} [Group Γ] [Finite Γ] (C N : Subgroup Γ)
    (_hNC : N ≤ C) (hN2 : ∀ g ∈ C, (∃ k : ℕ, orderOf g = 2 ^ k) → g ∈ N) :
    Odd (N.subgroupOf C).index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 ↥C) := inferInstance
  have hPN : (P : Subgroup ↥C) ≤ N.subgroupOf C := by
    intro g hg
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 P.isPGroup ⟨g, hg⟩
    refine hN2 (g : Γ) g.2 ⟨k, ?_⟩
    rw [Subgroup.orderOf_coe g, ← hk]
    exact (Subgroup.orderOf_mk g hg).symm
  have h1 : (N.subgroupOf C).index ∣ (P : Subgroup ↥C).index := Subgroup.index_dvd_of_le hPN
  have h2 : ¬ 2 ∣ (P : Subgroup ↥C).index := P.not_dvd_index
  exact (Nat.odd_iff.2 (by omega)).of_dvd_nat h1

theorem om3_exists_nat_pow {G : Type*} [Group G] {x : G} (hord : orderOf x = 7)
    {c : G} (hc : c ∈ Subgroup.zpowers x) : ∃ k : ℕ, x ^ k = c := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hc
  refine ⟨(n % 7).toNat, ?_⟩
  rw [← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num : (7 : ℤ) ≠ 0))]
  have h1 : x ^ (n % (7 : ℤ)) = x ^ n := by
    have h := zpow_mod_orderOf x n
    rwa [hord] at h
  rw [h1, hn]

theorem orderOf_dvd_two_of_dvd_sq_sub_one {p n : ℕ} (hn : ¬ p ∣ n) (h : p ∣ n ^ 2 - 1) :
    orderOf ((n : ℕ) : ZMod p) ∣ 2 := by
  apply orderOf_dvd_of_pow_eq_one
  have hn0 : n ≠ 0 := fun h0 => hn (h0 ▸ dvd_zero p)
  have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn0)
  have h1 := (ZMod.natCast_eq_zero_iff (n ^ 2 - 1) p).2 h
  rw [Nat.cast_sub hn1] at h1
  push_cast at h1
  exact sub_eq_zero.1 h1

theorem orderOf_eq_four_of {X : Type*} [Group X] {g : X} (h4 : g ^ 4 = 1) (h2 : g * g ≠ 1) :
    orderOf g = 4 := by
  have hdvd : orderOf g ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h4
  obtain ⟨m, hm, hmo⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  interval_cases m
  · rw [pow_zero, orderOf_eq_one_iff] at hmo
    exact absurd (by rw [hmo, one_mul]) h2
  · have := pow_orderOf_eq_one g
    rw [hmo, pow_one, pow_two] at this
    exact absurd this h2
  · exact hmo

theorem orderOf_eq_four_of_pow_four_eq_one_of_sq_ne_one {G : Type} [Group G] {x : G}
    (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 4) h4 ?_
  intro p hp hpdiv
  have hp_le : p ≤ 4 := Nat.le_of_dvd (by norm_num) hpdiv
  have hp_ge : 2 ≤ p := hp.two_le
  interval_cases p
  · rw [show 4 / 2 = 2 by norm_num]; exact h2
  · norm_num at hpdiv
  · norm_num at hp

theorem orderOf_eq_prime_of_mem_of_card_eq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} (hH : Nat.card H = p) {u : G} (hu : u ∈ H) (hne : u ≠ 1) :
    orderOf u = p := by
  have hdvd : orderOf u ∣ p := by
    have h := orderOf_dvd_natCard (⟨u, hu⟩ : H)
    rwa [hH, Subgroup.orderOf_mk] at h
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne
  · exact h

lemma orderOf_eq_two_of_card_two {Lb : Type*} [Group Lb] {P : Subgroup Lb}
    (hP : Nat.card P = 2) {a : Lb} (ha : a ∈ P) (ha1 : a ≠ 1) : orderOf a = 2 := by
  have hdvd : orderOf a ∣ 2 := by
    have h := orderOf_dvd_natCard (⟨a, ha⟩ : P)
    rw [Subgroup.orderOf_mk, hP] at h
    exact h
  have hne : orderOf a ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact absurd h hne
  · exact h

lemma orderOf_eq_two_of_sq_eq_one_of_ne_one {G : Type*} [Group G] {a : G}
    (ha : a ^ 2 = 1) (ha1 : a ≠ 1) : orderOf a = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr ha) with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) ha1
  · exact h

theorem orderOf_map_of_injOn {K G : Type} [Group K] [Group G] (ψ : K →* G) {S : Subgroup K}
    (hinj : ∀ r ∈ S, ∀ s ∈ S, ψ r = ψ s → r = s) {x : K} (hx : x ∈ S) :
    orderOf (ψ x) = orderOf x := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro h
    exact hinj (x ^ n) (S.pow_mem hx n) 1 S.one_mem (by rw [map_pow, h, map_one])
  · intro h
    rw [← map_pow, h, map_one]

theorem orderOf_mul_center_two {G : Type} [Group G] {a z : G}
    (ha : a ∈ Subgroup.center G) (ha2 : orderOf a = 2) (hz2 : orderOf z = 2)
    (hne : a * z ≠ 1) : orderOf (a * z) = 2 := by
  have haa : a ^ 2 = 1 := by rw [← ha2]; exact pow_orderOf_eq_one a
  have hzz : z ^ 2 = 1 := by rw [← hz2]; exact pow_orderOf_eq_one z
  have hcomm : a * z = z * a := (Subgroup.mem_center_iff.mp ha z).symm
  apply orderOf_eq_prime
  · calc (a * z) ^ 2 = a * (z * a) * z := by rw [pow_two]; group
      _ = a * (a * z) * z := by rw [← hcomm]
      _ = a * a * (z * z) := by group
      _ = 1 := by rw [← pow_two, ← pow_two, haa, hzz, mul_one]
  · exact hne

theorem orderOf_mul_eq_two_of_comm {G : Type*} [Group G] {x y : G}
    (hx : x * x = 1) (hy : y * y = 1) (hc : x * y = y * x) (hne : x * y ≠ 1) :
    orderOf (x * y) = 2 := by
  have hcomm : Commute x y := hc
  have hpow : (x * y) ^ 2 = 1 := by
    rw [hcomm.mul_pow 2, pow_two, pow_two, hx, hy]
    simp
  exact orderOf_eq_prime hpow hne

theorem orderOf_mul_of_order_three {M : Type*} [Group M] {a b : M} (ha : orderOf a = 3)
    (hb : orderOf b = 3) (hab : Commute a b) (hnot : b ∉ Subgroup.zpowers a) :
    orderOf (a * b) = 3 := by
  have hp1 : a ^ 3 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hp2 : b ^ 3 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  refine orderOf_eq_prime (by rw [hab.mul_pow, hp1, hp2, one_mul]) fun h => hnot ?_
  rw [eq_inv_of_mul_eq_one_right h]
  exact Subgroup.inv_mem _ (Subgroup.mem_zpowers a)

theorem orderOf_ne_one_and_ne_two {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (h1 : ¬ p ∣ q - 1)
    (h2 : ¬ p ∣ q + 1) : orderOf (q : ZMod p) ≠ 1 ∧ orderOf (q : ZMod p) ≠ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn1 : (q : ZMod p) ≠ 1 := fun h => h1 ((ZMod.natCast_eq_zero_iff _ p).1 (by
    rw [Nat.cast_sub hq, Nat.cast_one, h, sub_self]))
  refine ⟨fun h => hn1 (orderOf_eq_one_iff.1 h), fun h => ?_⟩
  have hsq : (q : ZMod p) * (q : ZMod p) = 1 := by
    rw [← sq, ← h, pow_orderOf_eq_one]
  rcases mul_self_eq_one_iff.1 hsq with h' | h'
  · exact hn1 h'
  · exact h2 ((ZMod.natCast_eq_zero_iff _ p).1 (by
      rw [Nat.cast_add, Nat.cast_one, h', neg_add_cancel]))

theorem orderOf_two_zmod_nine : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

theorem orderOf_two_zmod_twentyNine : orderOf (2 : ZMod 29) = 28 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

theorem perm_fin_eight_orderOf_dvd_840 (σ : Equiv.Perm (Fin 8)) : orderOf σ ∣ 840 := by
  rw [← Equiv.Perm.lcm_cycleType]
  refine Multiset.lcm_dvd.2 fun n hn => ?_
  have hn2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
  have hn8 : n ≤ 8 := by
    have h1 := Equiv.Perm.le_card_supportFinset_of_mem_cycleType hn
    have h2 : σ.supportFinset.card ≤ 8 := by simpa using Finset.card_le_univ σ.supportFinset
    exact h1.trans h2
  interval_cases n <;> decide

theorem pow_four_eq_one_of_orderOf_eq_four {N : Type*} [Group N] {x : N}
    (hx : orderOf x = 4) : x ^ 4 = 1 := by
  rw [← hx]
  exact pow_orderOf_eq_one x

theorem pow_four_of_orderOf {G : Type*} [Monoid G] {x : G} (hx : orderOf x = 4) :
    x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by
  refine ⟨by rw [← hx]; exact pow_orderOf_eq_one x, fun h => ?_⟩
  have := orderOf_dvd_of_pow_eq_one h
  rw [hx] at this
  norm_num at this

lemma pow_two_eq_one_of_isConj {G : Type} [Group G] {a x : G} (ha : orderOf a = 2)
    (hx : IsConj a x) : x ^ 2 = 1 := by
  have ho : orderOf x = 2 := by
    obtain ⟨c, hc⟩ := isConj_iff.1 hx
    rw [← hc, ← MulAut.conj_apply c a, MulEquiv.orderOf_eq, ha]
  rw [← ho]
  exact pow_orderOf_eq_one x

theorem pow_two_ne_one_of_orderOf_eq_four {N : Type*} [Group N] {x : N}
    (hx : orderOf x = 4) : x ^ 2 ≠ 1 := fun h => by
  have := orderOf_dvd_of_pow_eq_one h
  rw [hx] at this
  omega

theorem qsExc_seven_le_of_dvd_orderOf {p q d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hpq : ¬ p ∣ q)
    (hd : 3 ∣ d) (he : orderOf (q : ZMod p) = d) : 7 ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).1 h)
  have h1 : d ∣ p - 1 := he ▸ ZMod.orderOf_dvd_card_sub_one hq0
  have h2 : 3 ∣ p - 1 := hd.trans h1
  omega

theorem r1f2_ne_one {G : Type*} [Group G] {x : G} (hx : orderOf x = 3) : x ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at hx
  norm_num at hx

theorem r876red_generator {M : Type} [Group M] [Finite M] {Z : Subgroup M}
    (hZ : Nat.card Z = 3) : ∃ z ∈ Z, orderOf z = 3 ∧ Z = Subgroup.zpowers z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Z) 3 (by rw [hZ])
  refine ⟨z, z.2, by rw [Subgroup.orderOf_coe, hz], ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.zpowers_le]; exact z.2
  · rw [hZ, Nat.card_zpowers, Subgroup.orderOf_coe, hz]

theorem rckRet_eq_of_central_odd {H : Type*} [Group H] {y₁ y₂ : H} {k : ℕ}
    (hc : y₁ * y₂⁻¹ ∈ Subgroup.center H) (hodd : Odd (orderOf (y₁ * y₂⁻¹)))
    (h₁ : y₁ ^ 2 ^ k = 1) (h₂ : y₂ ^ 2 ^ k = 1) : y₁ = y₂ := by
  have hcent : Commute (y₁ * y₂⁻¹) y₂ := (Subgroup.mem_center_iff.mp hc y₂).symm
  have hceq : (y₁ * y₂⁻¹) * y₂ = y₁ := by group
  have hpow : (y₁ * y₂⁻¹) ^ 2 ^ k = 1 := by
    have h : ((y₁ * y₂⁻¹) * y₂) ^ 2 ^ k = 1 := by rw [hceq, h₁]
    rw [hcent.mul_pow (2 ^ k), h₂, mul_one] at h
    exact h
  have hdvd : orderOf (y₁ * y₂⁻¹) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hm0 : m = 0 := by
    by_contra hne
    have h2 : Even (2 ^ m) := Nat.even_pow.2 ⟨even_two, hne⟩
    rw [← hm] at h2
    exact (Nat.not_even_iff_odd.2 hodd) h2
  rw [hm0, pow_zero, orderOf_eq_one_iff] at hm
  exact mul_inv_eq_one.1 hm

open scoped commutatorElement in
theorem s16g_commutator_comm_of_card {L : Type*} [Group L] {O : Subgroup L} {p k : ℕ}
    (hp : p.Prime) (hk : k = 1 ∨ k = 2) (hO : Nat.card O = 2 * p ^ k) :
    ∀ a ∈ ⁅O, O⁆, ∀ b ∈ ⁅O, O⁆, a * b = b * a := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have : Finite O := Nat.finite_of_card_ne_zero (by rw [hO]; omega)
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := O) p (n := k)
    ⟨2, by rw [hO]; ring⟩
  have hidx : P.index = 2 := by
    have h := Subgroup.card_mul_index P
    rw [hP, hO] at h
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have : P.Normal := Subgroup.normal_of_index_eq_two hidx
  have hPcomm : ∀ x y : P, x * y = y * x := by
    rcases hk with rfl | rfl
    · have := isCyclic_of_prime_card (hP.trans (pow_one p))
      exact fun x y => mul_comm' x y
    · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
      exact fun x y => mul_comm' x y
  have hQcard : Nat.card (O ⧸ P) = 2 := by
    rw [← Subgroup.index_eq_card]
    exact hidx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isCyclic_of_prime_card hQcard
  have hcomm : ∀ x y : O, ⁅x, y⁆ ∈ P := by
    intro x y
    have h : (QuotientGroup.mk' P) ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm' _ _)
    exact (QuotientGroup.eq_one_iff _).1 h
  have hle : ⁅O, O⁆ ≤ P.map O.subtype := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    exact ⟨⁅(⟨x, hx⟩ : O), ⟨y, hy⟩⁆, hcomm _ _, by simp [commutatorElement_def]⟩
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := hle ha
  obtain ⟨b', hb', rfl⟩ := hle hb
  exact congrArg (fun z : P => O.subtype z.1) (hPcomm ⟨a', ha'⟩ ⟨b', hb'⟩)

theorem s16h_three_le_orderOf_two_zmod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q ≠ 3) : 3 ≤ orderOf (2 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hpos : 0 < orderOf (2 : ZMod q) := by
    have h := orderOf_pos (Units.mk0 (2 : ZMod q) h2ne0)
    rw [← orderOf_units, Units.val_mk0] at h
    exact h
  have hle : 1 ≤ 2 ^ orderOf (2 : ZMod q) := Nat.one_le_pow _ 2 (by norm_num)
  have hdvd : q ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
    have h2 : ((2 ^ orderOf (2 : ZMod q) : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_pow]; exact pow_orderOf_eq_one (2 : ZMod q)
    have h3 : ((2 ^ orderOf (2 : ZMod q) - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hle, h2]; simp
    exact (ZMod.natCast_eq_zero_iff (2 ^ orderOf (2 : ZMod q) - 1) q).mp h3
  by_contra h
  have hd : orderOf (2 : ZMod q) = 1 ∨ orderOf (2 : ZMod q) = 2 := by omega
  rcases hd with h1 | h2
  · rw [h1] at hdvd
    norm_num at hdvd
    exact hq.ne_one hdvd
  · rw [h2] at hdvd
    norm_num at hdvd
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hdvd)

theorem s16h_zp_eq_of_mem_zp_of_prime {G : Type} [Group G] [Finite G]
    {g x : G} {p : ℕ} (hp : p.Prime) (hg : orderOf g = p)
    (hx : x ∈ Subgroup.zpowers g) (hx1 : x ≠ 1) :
    Subgroup.zpowers x = Subgroup.zpowers g := by
  have hdvd : orderOf x ∣ p := hg ▸ orderOf_dvd_of_mem_zpowers hx
  have hne : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
  have hxp : orderOf x = p := by
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exact absurd h hne
    · exact h
  have hxle : Subgroup.zpowers x ≤ Subgroup.zpowers g := Subgroup.zpowers_le.mpr hx
  refine Subgroup.eq_of_le_of_card_ge hxle ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, hxp, hg]

theorem s16t3_a6mod_mem_of_odd_order_of_relIndex_le_two {G : Type*} [Group G] [Finite G]
    {L N : Subgroup G} (hLN : (L.subgroupOf N).Normal) (h : L.relIndex N ≤ 2)
    {x : G} (hxN : x ∈ N) (hx : Odd (orderOf x)) : x ∈ L := by
  set x' : ↥N := ⟨x, hxN⟩ with hx'
  set q : ↥N ⧸ L.subgroupOf N := QuotientGroup.mk' (L.subgroupOf N) x' with hq
  have hq_dvd : orderOf q ∣ L.relIndex N := by
    rw [Subgroup.relIndex]
    exact orderOf_dvd_natCard q
  have hq2 : orderOf q ∣ 2 := by
    have hpos : 0 < L.relIndex N := by
      rw [Subgroup.relIndex]
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    rcases (by omega : L.relIndex N = 1 ∨ L.relIndex N = 2) with h1 | h2
    · rw [h1] at hq_dvd
      exact Nat.dvd_one.mp hq_dvd ▸ one_dvd 2
    · rwa [h2] at hq_dvd
  have hqx : orderOf q ∣ orderOf x := by
    apply orderOf_dvd_of_pow_eq_one
    have hx'ord : (x' : ↥N) ^ orderOf x = 1 := by
      rw [← show orderOf (x' : ↥N) = orderOf x from (Subgroup.orderOf_coe x').symm]
      exact pow_orderOf_eq_one _
    calc q ^ orderOf x = QuotientGroup.mk' (L.subgroupOf N) ((x' : ↥N) ^ orderOf x) := by
          rw [hq, ← map_pow]
      _ = 1 := by rw [hx'ord, map_one]
  have hq1 : orderOf q = 1 := by
    have hcop : Nat.Coprime 2 (orderOf x) := hx.coprime_two_left
    have hd := Nat.dvd_gcd hq2 hqx
    rw [hcop.gcd_eq_one] at hd
    exact Nat.dvd_one.mp hd
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff x').mp (orderOf_eq_one_iff.mp hq1))

theorem section13_exists_prime_order_subgroup_le_of_ne_bot
    {G : Type u} [Group G] [Finite G] {P : Subgroup G} (hPne : P ≠ ⊥) :
    ∃ p : Nat.Primes, ∃ R : Subgroup G, R ≤ P ∧ Nat.card R = p.val := by
  classical
  have hcard_ne_one : Nat.card P ≠ 1 := by
    intro hcard
    exact hPne ((Subgroup.eq_bot_iff_card (H := P)).2 hcard)
  obtain ⟨p, hpprime, hpdiv⟩ := Nat.exists_prime_and_dvd hcard_ne_one
  let : Fact p.Prime := ⟨hpprime⟩
  obtain ⟨a, ha_order⟩ := exists_prime_orderOf_dvd_card' (G := P) p hpdiv
  let R : Subgroup G := Subgroup.zpowers ((a : P) : G)
  have hRleP : R ≤ P := Subgroup.zpowers_le.2 a.property
  let q : Nat.Primes := ⟨p, hpprime⟩
  have horderG : orderOf ((a : P) : G) = q.val := by
    simpa [q, Subgroup.orderOf_coe] using ha_order
  have hRcard : Nat.card R = q.val := by
    simp [R, Nat.card_zpowers, horderG]
  exact ⟨q, R, hRleP, hRcard⟩

theorem spBlock_exists_hom {G : Type*} [Group G] {H : Subgroup G} {g : G} (hg : g ∈ H)
    {n : ℕ} [NeZero n] (hn : orderOf g = n) :
    ∃ ρ : Multiplicative (ZMod n) →* H, Function.Injective ρ ∧
      ∀ c, ((ρ c : H) : G) ∈ Subgroup.zpowers g := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = Nat.card (Subgroup.zpowers g) := by
    rw [Nat.card_zpowers, hn, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let e := mulEquivOfCyclicCardEq hcard
  exact ⟨(Subgroup.inclusion (Subgroup.zpowers_le.2 hg)).comp e.toMonoidHom,
    (Subgroup.inclusion_injective (Subgroup.zpowers_le.2 hg)).comp e.injective,
    fun c => (e c).2⟩

theorem sq_ne_pow_four_of_orderOf {G : Type*} [Group G] {y : G} (h : orderOf y = 4) : y ^ 2 ≠ 1 ∧ y ^ 4 = 1 := by
  refine ⟨fun e => ?_, by rw [← h]; exact pow_orderOf_eq_one y⟩
  have := orderOf_dvd_of_pow_eq_one e
  rw [h] at this
  exact absurd this (by norm_num)

theorem three_le_orderOf_of_ne {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc1 : orderOf ((2 : ZMod p) ^ f) ≠ 1) (hc2 : orderOf ((2 : ZMod p) ^ f) ≠ 2) :
    3 ≤ orderOf ((2 : ZMod p) ^ f) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h0 : (2 : ZMod p) ^ f ≠ 0 := pow_ne_zero f h2
  have hfin : orderOf ((2 : ZMod p) ^ f) ≠ 0 := by
    have : orderOf ((2 : ZMod p) ^ f) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
    intro h
    rw [h, zero_dvd_iff] at this
    have := hp.two_le
    omega
  omega

theorem uc22s218_u4_orderOf_ne_one {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q + 1) :
    orderOf (-(q : ZMod p)) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Ne, orderOf_eq_one_iff, neg_eq_iff_add_eq_zero]
  intro h
  apply hpq
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

open scoped commutatorElement in
theorem w16g_conj_commutatorElement_eq_inv {G : Type*} [Group G] {t : G}
    (ht : orderOf t = 2) (e : G) : t * ⁅e, t⁆ * t⁻¹ = ⁅e, t⁆⁻¹ := by
  have htt : t * t = 1 := by rw [← sq, ← ht, pow_orderOf_eq_one]
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_left htt
  have key : (e * t * e⁻¹ * t) * (t * e * t * e⁻¹) = 1 := by
    calc (e * t * e⁻¹ * t) * (t * e * t * e⁻¹)
        = e * t * e⁻¹ * (t * t) * e * t * e⁻¹ := by group
      _ = e * t * e⁻¹ * e * t * e⁻¹ := by rw [htt, mul_one]
      _ = e * (t * t) * e⁻¹ := by group
      _ = 1 := by rw [htt, mul_one, mul_inv_cancel]
  rw [commutatorElement_def, hti]
  calc t * (e * t * e⁻¹ * t) * t = t * e * t * e⁻¹ * (t * t) := by group
    _ = t * e * t * e⁻¹ := by rw [htt, mul_one]
    _ = (e * t * e⁻¹ * t)⁻¹ := (inv_eq_of_mul_eq_one_right key).symm

theorem w_conj_eq_inv {G : Type*} [Group G]
    (hnc : ∀ k d : G, orderOf k = 4 → orderOf d = 3 → k * d ≠ d * k) {d w : G}
    (hd : orderOf d = 3) (hw : orderOf w = 4) (hwd : w * d * w⁻¹ ∈ Subgroup.zpowers d) :
    w * d * w⁻¹ = d⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hwd
  rw [← zpow_mod_orderOf, hd] at hk
  have hd3 : d ^ 3 = 1 := by rw [← hd]; exact pow_orderOf_eq_one d
  have hk3 : k % ((3 : ℕ) : ℤ) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨ k % ((3 : ℕ) : ℤ) = 2 := by omega
  rcases hk3 with h | h | h <;> rw [h] at hk
  · exfalso
    rw [zpow_zero] at hk
    have hd1 : d = 1 := by
      calc d = w⁻¹ * (w * d * w⁻¹) * w := by group
        _ = 1 := by rw [← hk]; group
    rw [hd1, orderOf_one] at hd
    norm_num at hd
  · exfalso
    rw [zpow_one] at hk
    refine hnc w d hw hd ?_
    calc w * d = (w * d * w⁻¹) * w := by group
      _ = d * w := by rw [← hk]
  · rw [← hk, zpow_two, eq_inv_iff_mul_eq_one, ← pow_three', hd3]

open Subgroup in
lemma zpowers_eq_one_or_self_of_orderOf {G : Type*} [Group G] {u : G}
    (hu : orderOf u = 2) : ∀ x ∈ zpowers u, x = 1 ∨ x = u := by
  intro x hx
  rw [Subgroup.mem_zpowers_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [← zpow_mod_orderOf u k, hu, Nat.cast_ofNat]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left; rw [h, zpow_zero]
  · right; rw [h, zpow_one]

section

open Matrix
variable (F : Type u) [Field F]

omit [Field F] in
theorem finite_field_of_card (p f : ℕ) (hp : p.Prime)
    (hcard : Nat.card F = p ^ f) : Finite F :=
  Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero f hp.ne_zero))

end

section

open Multiplicative
variable {p : ℕ} {H : Type} {R : Type} [Group H] [Group R]

theorem dvd_card_map [Finite H] {φ : H →* R} (hp : p.Prime)
    (hkerp : ∀ z ∈ φ.ker, z ^ p = 1 → z = 1) {S : Subgroup H} (hdvd : p ∣ Nat.card S) :
    p ∣ Nat.card (S.map φ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := S) p hdvd
  have hxH : orderOf (x : H) = p := by rw [Subgroup.orderOf_coe]; exact hx
  have hxp : (x : H) ^ p = 1 := by rw [← hxH]; exact pow_orderOf_eq_one _
  have hne : φ x ≠ 1 := by
    intro h1
    have h2 := hkerp _ (MonoidHom.mem_ker.mpr h1) hxp
    rw [h2, orderOf_one] at hxH
    exact hp.one_lt.ne hxH
  have hφx : orderOf (φ x) = p := orderOf_eq_prime (by rw [← map_pow, hxp, map_one]) hne
  rw [← hφx]
  exact Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_map_of_mem φ x.2)

end

section

open Subgroup
variable {G : Type*} [Group G]

end

section

open Subgroup
variable {G : Type} [Group G]

theorem mem_of_two_power_of_odd_index {X N : Subgroup G}
    (hN : (N.subgroupOf X).Normal) (hodd : Odd (N.subgroupOf X).index) {g : G} (hg : g ∈ X)
    (hk : ∃ k : ℕ, orderOf g = 2 ^ k) : g ∈ N := by
  obtain ⟨k, hk⟩ := hk
  set gX : ↥X := ⟨g, hg⟩ with hgX
  have hgo : orderOf gX = 2 ^ k := by
    rw [hgX, Subgroup.orderOf_mk]
    exact hk
  have h1 : orderOf (gX : ↥X ⧸ N.subgroupOf X) ∣ 2 ^ k :=
    hgo ▸ orderOf_map_dvd (QuotientGroup.mk' (N.subgroupOf X)) gX
  have h2 : orderOf (gX : ↥X ⧸ N.subgroupOf X) ∣ (N.subgroupOf X).index := by
    rw [Subgroup.index_eq_card]
    exact _root_.orderOf_dvd_natCard _
  have h3 : Odd (orderOf (gX : ↥X ⧸ N.subgroupOf X)) := Odd.of_dvd_nat hodd h2
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have hj0 : j = 0 := by
    by_contra hj0
    rw [hj] at h3
    exact (Nat.not_odd_iff_even.mpr (Nat.even_pow.mpr ⟨even_two, hj0⟩)) h3
  rw [hj0, pow_zero] at hj
  have h4 : (gX : ↥X ⧸ N.subgroupOf X) = 1 := orderOf_eq_one_iff.mp hj
  have h5 : gX ∈ N.subgroupOf X := (QuotientGroup.eq_one_iff gX).mp h4
  exact h5

lemma pow_four_eq_one_of_orderOf_four {x : G} (h : orderOf x = 4) : x ^ 4 = 1 := by
  rw [← h]; exact pow_orderOf_eq_one x

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem exists_orderOf_four_of_cyclic {A : Subgroup G} (hAcyc : IsCyclic A)
    (h4 : 4 ∣ Nat.card A) : ∃ ζ ∈ A, orderOf ζ = 4 := by
  have : IsCyclic ↥A := hAcyc
  have : Fintype ↥A := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥A)
  have h4' : 4 ∣ orderOf x := by rw [hx]; exact h4
  have hx0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
  refine ⟨((x ^ (orderOf x / 4) : ↥A) : G), (x ^ (orderOf x / 4)).2, ?_⟩
  rw [Subgroup.orderOf_coe]
  exact orderOf_pow_orderOf_div hx0 h4'

omit [Finite G] in
theorem rk3_mem_of_coprime {H N : Subgroup G} (hNn : (N.subgroupOf H).Normal)
    (hN3 : (N.subgroupOf H).index = 3) {g : G} (hgH : g ∈ H)
    (hg : Nat.Coprime 3 (orderOf g)) : g ∈ N := by
  have := hNn
  have hcard : Nat.card (H ⧸ N.subgroupOf H) = 3 := hN3
  have h1 : orderOf (QuotientGroup.mk' (N.subgroupOf H) ⟨g, hgH⟩) ∣ 3 := by
    rw [← hcard]
    exact orderOf_dvd_natCard _
  have h2 : orderOf (QuotientGroup.mk' (N.subgroupOf H) ⟨g, hgH⟩) ∣ orderOf g := by
    have h2' : orderOf (⟨g, hgH⟩ : H) = orderOf g := (Subgroup.orderOf_coe (⟨g, hgH⟩ : H)).symm
    rw [← h2']
    exact orderOf_map_dvd _ _
  have h3 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hg) h2
  exact mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (orderOf_eq_one_iff.1 h3))

omit [Finite G] in
theorem sec5b_K514_orderOf_conj {x u : G} (hu : u * u = 1) (hu1 : u ≠ 1) :
    orderOf (x⁻¹ * u * x) = 2 := by
  have hu2 : orderOf u = 2 := orderOf_eq_prime (by rw [pow_two]; exact hu) hu1
  rw [← hu2]
  exact (SemiconjBy.orderOf_eq x⁻¹ (by
    show x⁻¹ * u = (x⁻¹ * u * x) * x⁻¹
    group)).symm

theorem sr629_centralizer_singleton_le_of_mem_zpowers {p : ℕ} (hp : p.Prime) {z y : G}
    (hz1 : z ≠ 1) (hzp : z ^ p = 1) (hy : y ∈ zpowers z) (hy1 : y ≠ 1) :
    centralizer ({y} : Set G) ≤ centralizer ({z} : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hyp : y ^ p = 1 := by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzp, one_zpow]
  have heq : zpowers y = zpowers z := by
    refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hy) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime hzp hz1, orderOf_eq_prime hyp hy1]
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (heq ▸ mem_zpowers z : z ∈ zpowers y)
  intro v hv
  rw [mem_centralizer_singleton_iff] at hv ⊢
  exact hk ▸ (Commute.zpow_right hv k).eq

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
theorem p65r3_mem_of_coprime {H N : Subgroup G} (hNn : (N.subgroupOf H).Normal)
    (hNp : (N.subgroupOf H).index = p) {g : G} (hgH : g ∈ H)
    (hg : Nat.Coprime p (orderOf g)) : g ∈ N := by
  have := hNn
  have hcard : Nat.card (H ⧸ N.subgroupOf H) = p := hNp
  have h1 : orderOf (QuotientGroup.mk' (N.subgroupOf H) ⟨g, hgH⟩) ∣ p := by
    rw [← hcard]
    exact orderOf_dvd_natCard _
  have h2 : orderOf (QuotientGroup.mk' (N.subgroupOf H) ⟨g, hgH⟩) ∣ orderOf g := by
    have h2' : orderOf (⟨g, hgH⟩ : H) = orderOf g := (Subgroup.orderOf_coe (⟨g, hgH⟩ : H)).symm
    rw [← h2']
    exact orderOf_map_dvd _ _
  have h3 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hg) h2
  exact mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (orderOf_eq_one_iff.1 h3))

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} {x : G}

theorem spw_mem_zpowers_of_cyclic {p : ℕ} [Fact p.Prime] {Z : Subgroup G} (hZ : IsCyclic Z) {x z : G}
    (hxZ : x ∈ Z) (hx1 : x ≠ 1) (hxp : x ^ p = 1) (hzZ : z ∈ Z) (hzp : z ^ p = 1) :
    z ∈ zpowers x := by
  by_cases hz1 : z = 1
  · rw [hz1]
    exact one_mem _
  have hxo : orderOf x = p := orderOf_eq_prime hxp hx1
  have hzo : orderOf z = p := orderOf_eq_prime hzp hz1
  set x' : Z := ⟨x, hxZ⟩ with hx'
  set z' : Z := ⟨z, hzZ⟩ with hz'
  have h1 : Nat.card (zpowers x') = Nat.card (zpowers z') := by
    rw [Nat.card_zpowers, Nat.card_zpowers]
    simp [hx', hz', Subgroup.orderOf_mk, hxo, hzo]
  have h2 : zpowers x' = zpowers z' := (IsCyclic.subgroup_eq_iff_card_eq).2 h1
  have h3 : z' ∈ zpowers x' := h2 ▸ mem_zpowers z'
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h3
  exact ⟨k, by simpa [hx', hz'] using congrArg Subtype.val hk⟩

theorem spw_mem_zpowers_of_mem_zpowers {p : ℕ} [Fact p.Prime] {x a : G} (hxo : orderOf x = p)
    (hao : orderOf a = p) (hxa : x ∈ zpowers a) : a ∈ zpowers x := by
  have heq : zpowers x = zpowers a :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hxa) (by rw [Nat.card_zpowers, Nat.card_zpowers, hao, hxo])
  rw [heq]
  exact mem_zpowers a

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem even_card_of_orderOf_eq_two {K : Subgroup X} {y : X} (hy : y ∈ K)
    (h2 : orderOf y = 2) : Even (Nat.card K) :=
  even_iff_two_dvd.mpr (h2 ▸ Subgroup.orderOf_dvd_natCard K hy)

theorem exists_pow_orderOf_prime {a : X} (ha : a ≠ 1) :
    ∃ e : ℕ, (orderOf (a ^ e)).Prime ∧ orderOf (a ^ e) ∣ orderOf a ∧ a ^ e ≠ 1 := by
  have h1 : orderOf a ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd h1
  have hord := orderOf_pow_orderOf_div (orderOf_pos a).ne' hra
  refine ⟨orderOf a / r, ?_, ?_, ?_⟩
  · rw [hord]
    exact hr
  · rw [hord]
    exact hra
  · intro h
    rw [h, orderOf_one] at hord
    exact hr.one_lt.ne hord

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem orderOf_eq_seven_of_mem_of_ne_one {X : Subgroup Y} (hX : Nat.card X = 7)
    {x : Y} (hx : x ∈ X) (hx1 : x ≠ 1) : orderOf x = 7 := by
  have hdvd : orderOf x ∣ 7 := by
    simpa [hX] using Subgroup.orderOf_dvd_natCard X hx
  rcases (Nat.dvd_prime Nat.prime_seven).mp hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hx1
  · exact h

end

section

open Subgroup
variable {Γ : Type} [Group Γ]

theorem burnsideF4ja_orderOf_eq_two_iff {x : Γ} : orderOf x = 2 ↔ x ≠ 1 ∧ x * x = 1 := by
  rw [orderOf_eq_prime_iff, pow_two]
  exact and_comm

end

section

open scoped MatrixGroups
open Subgroup
variable {G : Type} [Group G]

theorem e15h2_eq_zpowers [Finite G] {M : Subgroup G} {w : G} (hwM : w ∈ M)
    (hw4 : orderOf w = 4) (hM4 : Nat.card M = 4) : M = zpowers w := by
  refine (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hwM) ?_).symm
  rw [Nat.card_zpowers, hw4, hM4]

end

section

open scoped MatrixGroups commutatorElement
open Subgroup
variable {J : Type} [Group J]

theorem smul_eq_of_inv_smul_mem_center {D : Type*} [Group D] [MulDistribMulAction J D] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hexp : ∀ d : D, d ^ q = 1) {u : J}
    (hu : u ^ p = 1) (hZ : ∀ z ∈ Subgroup.center D, u • z = z)
    (hx : ∀ x : D, x⁻¹ * (u • x) ∈ Subgroup.center D) (x : D) : u • x = x := by
  set z : D := x⁻¹ * (u • x) with hz
  have hzc : u • z = z := hZ z (hx x)
  have hux : u • x = x * z := by rw [hz, mul_inv_cancel_left]
  have hk : ∀ k : ℕ, (u ^ k) • x = x * z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, smul_mul', hux, smul_pow', hzc, pow_succ', mul_assoc]
  have hzp : z ^ p = 1 := by
    have := hk p
    rw [hu, one_smul] at this
    exact (mul_eq_left.mp this.symm)
  have hzq : z ^ q = 1 := hexp z
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hz1 : z = 1 := by
    have := pow_gcd_eq_one.mpr ⟨hzp, hzq⟩
    rwa [hcop.gcd_eq_one, pow_one] at this
  rw [hux, hz1, mul_one]

end

section

open scoped Pointwise
open Subgroup
variable {X : Type*} [Group X] [Finite X]

theorem exists_involution_mem_of_even {L : Subgroup X} (hL : Even (Nat.card L)) :
    ∃ t ∈ L, orderOf t = 2 := by
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := L) 2 (even_iff_two_dvd.mp hL)
  exact ⟨t, t.2, (Subgroup.orderOf_coe t).trans ht⟩

end

section

open scoped Pointwise
variable {G : Type u} [Group G]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

set_option linter.unusedSectionVars false in
theorem orderOf_eq_of_pow_ne_one {u x : G} {n : ℕ} (hn : 1 ≤ n)
    (hu : orderOf u = 2 ^ n) (hx : x ∈ Subgroup.zpowers u) (hx1 : x ^ (2 ^ n / 2) ≠ 1) :
    orderOf x = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hhalf : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ]; omega
  rw [hhalf] at hx1
  refine orderOf_eq_prime_pow hx1 ?_
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hu, pow_orderOf_eq_one,
    one_zpow]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {z : G} (hz : orderOf z = 2) {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

end

section

open scoped Pointwise
variable {H : Type} [Group H] [Finite H] {b : H}

omit [Finite H] in
theorem eq_or_eq_inv_of_mem_zpowers' {b : H} (hb : orderOf b = 3) {x : H}
    (hx : x ∈ Subgroup.zpowers b) (hx1 : x ≠ 1) : x = b ∨ x = b⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_mod_orderOf, hb] at hx1 ⊢
  have hk : (k % ((3 : ℕ) : ℤ)) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨
      k % ((3 : ℕ) : ℤ) = 2 := by omega
  rcases hk with h0 | h0 | h0 <;> rw [h0] at hx1 ⊢
  · exact absurd (zpow_zero b) hx1
  · left; exact zpow_one b
  · right
    have hb3 : b ^ 3 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hb3])

end

section

open scoped Pointwise
variable {Y : Type} [Group Y]

theorem exists_mem_orderOf_five [Finite Y] {K : Subgroup Y} (h5 : 5 ∣ Nat.card ↥K) :
    ∃ s : Y, s ∈ K ∧ orderOf s = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥K) 5 h5
  exact ⟨x.1, x.2, (Subgroup.orderOf_coe x).trans hx⟩

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ]

lemma solv_cube_of_mem {e y : Γ} (he : orderOf e = 3) (hy : y ∈ Subgroup.zpowers e) :
    y ^ 3 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (he ▸ orderOf_dvd_of_mem_zpowers hy)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type u} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem zpowers_eq_of_prime_natCard {R : Subgroup G} (hR : (Nat.card ↥R).Prime)
    {k : G} (hk : k ∈ R) (hk1 : k ≠ 1) : Subgroup.zpowers k = R := by
  have : Finite ↥R := Nat.finite_of_card_ne_zero hR.pos.ne'
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hk) ?_
  have hdvd : orderOf k ∣ Nat.card ↥R := by
    rw [← Nat.card_zpowers k]
    exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.2 hk)
  rcases (Nat.dvd_prime hR).1 hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.1 h) hk1
  · rw [Nat.card_zpowers, h]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem mem_of_relIndex_eq_two_of_odd {N M : Subgroup G} (hidx : N.relIndex M = 2)
    {x : G} (hx : x ∈ M) (hodd : Odd (orderOf x)) : x ∈ N := by
  have hsq : x * x ∈ N := by
    have := Subgroup.mul_self_mem_of_index_two hidx ⟨x, hx⟩
    rwa [Subgroup.mem_subgroupOf] at this
  obtain ⟨k, hk⟩ := hodd
  have h1 : x ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one x
  have h2 : x = (x * x) ^ (k + 1) := by
    have : (x * x) ^ (k + 1) = x ^ (2 * k + 1) * x := by
      rw [← pow_two, ← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
    rw [this, h1, one_mul]
  rw [h2]
  exact Subgroup.pow_mem _ hsq _

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem zpowers_ne_bot_of_orderOf_eq_two {u : G} (hu2 : orderOf u = 2) :
    zpowers u ≠ ⊥ := fun h => by
  rw [zpowers_eq_bot] at h
  rw [h, orderOf_one] at hu2
  norm_num at hu2

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W] {X : Subgroup (MulAut W)} {p : ℕ}

end

section

open scoped commutatorElement
open scoped Pointwise
variable {G : Type} [Group G]

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem y4aTypes_orderOf {t x : G} (ht : orderOf t = 2) (hx : IsConj t x) :
    orderOf x = 2 := by
  obtain ⟨c, hc⟩ := hx
  rw [← SemiconjBy.orderOf_eq _ hc, ht]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

theorem casealpha_zpowers_eq {p : ℕ} (hp : p.Prime) {g x : G} (hxo : orderOf x = p)
    (hgp : g ^ p = 1) (hg : g ∈ Subgroup.zpowers x) (hg1 : g ≠ 1) :
    Subgroup.zpowers g = Subgroup.zpowers x := by
  have hgo : orderOf g = p := by
    rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hgp) with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hg1
    · exact h
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hg)
  rw [Nat.card_zpowers, Nat.card_zpowers, hgo, hxo]

end

section

open scoped commutatorElement
variable {K : Type} [Group K] [Finite K] {p : ℕ}

end

section

open scoped commutatorElement
variable {n : ℕ} [hn : Fact n.Prime]

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem not_mem_of_orderOf_two {K : Subgroup Γ} {r : Γ} (hr : orderOf r = 2)
    (hK : Odd (Nat.card K)) : r ∉ K := by
  intro hrK
  have h := Subgroup.orderOf_dvd_natCard K hrK
  rw [hr] at h
  exact Nat.not_even_iff_odd.2 hK (even_iff_two_dvd.2 h)

end

section

open scoped commutatorElement
variable {Ω : Type} [Group Ω] [Finite Ω]

omit [Finite Ω] in
theorem eq_one_of_pow_prime_of_mem_ker {p : ℕ} (hp : p.Prime) {H : Type} [Group H] {π : H →* Ω}
    (hN : ¬ p ∣ Nat.card π.ker) {u : H} (hu : u ^ p = 1) (hπ : π u = 1) : u = 1 := by
  have hker : u ∈ π.ker := hπ
  by_contra hne
  have hord : orderOf u = p := by
    rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hu) with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hne
    · exact h
  exact hN (by rw [← hord]; exact Subgroup.orderOf_dvd_natCard π.ker hker)

end

section

variable {G : Type u} [Group G]

theorem exists_two_part_odd_part [Finite G] (c : G) :
    ∃ a b : G, c = b * a ∧ a ∈ Subgroup.zpowers c ∧ b ∈ Subgroup.zpowers c ∧
      (∃ k : ℕ, a ^ 2 ^ k = 1) ∧ Odd (orderOf b) := by
  obtain ⟨s, t, ht, hm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos c).ne'
  have hcop : Nat.Coprime (2 ^ s) t := (Nat.coprime_two_left.2 ht).pow_left s
  obtain ⟨e, he0, he1⟩ := Nat.chineseRemainder hcop 0 1
  obtain ⟨u, hu⟩ := (Nat.modEq_zero_iff_dvd).1 he0
  obtain ⟨w, hw⟩ := Nat.modEq_iff_dvd.1 he1
  refine ⟨c ^ ((1 : ℤ) - e), c ^ e, ?_, Subgroup.zpow_mem _ (Subgroup.mem_zpowers c) _,
    Subgroup.pow_mem _ (Subgroup.mem_zpowers c) e, ⟨s, ?_⟩, ?_⟩
  · rw [← zpow_natCast, ← zpow_add]
    simp
  · have hexp : ((1 : ℤ) - e) * ((2 ^ s : ℕ) : ℤ) = (orderOf c : ℤ) * w := by
      have h : (1 : ℤ) - e = t * w := by exact_mod_cast hw
      rw [h, hm]
      push_cast
      ring
    rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  · have h1 : (c ^ e) ^ t = 1 := by
      rw [← pow_mul, hu, show 2 ^ s * u * t = orderOf c * u by rw [hm]; ring, pow_mul,
        pow_orderOf_eq_one, one_pow]
    exact Odd.of_dvd_nat ht (orderOf_dvd_of_pow_eq_one h1)

end

section

variable {G : Type*} [Group G]

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem dvd_of_pow_mem_normalizer_crit {K : Subgroup G} {v : G} {p : ℕ} (hp : p.Prime)
    (hvp : orderOf v = p) (hv : v ∉ Subgroup.normalizer (K : Set G)) {k : ℕ}
    (hk : v ^ k ∈ Subgroup.normalizer (K : Set G)) : p ∣ k := by
  by_contra hpk
  apply hv
  have hcop : Nat.Coprime k (orderOf v) := by
    rw [hvp]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk).symm
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hm]
  exact Subgroup.pow_mem _ hk m

end

section

variable {G : Type} [Group G]

theorem forall_zpow_iff {u y : G} {α : ℤ} (hyu : y * u * y⁻¹ = u ^ α) (ε : ℤ) :
    (∀ x ∈ Subgroup.zpowers u, y * x * y⁻¹ = x ^ ε) ↔ (orderOf u : ℤ) ∣ α - ε := by
  have key : (orderOf u : ℤ) ∣ α - ε ↔ u ^ α = u ^ ε := by
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]
  rw [key]
  constructor
  · intro h
    rw [← hyu]
    exact h u (Subgroup.mem_zpowers u)
  · intro h x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← conj_zpow, hyu, h, ← zpow_mul, ← zpow_mul, mul_comm]

theorem l515S_orderOf_eq_four {a t : G} (haa : a * a = t) (ht2 : t * t = 1) (ht1 : t ≠ 1) :
    orderOf a = 4 := by
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · rw [pow_one, sq, haa]
    exact ht1
  · rw [show (2 : ℕ) ^ (1 + 1) = 2 + 2 from rfl, pow_add, sq, haa, ht2]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_zpowers_eq_of_pow {p : ℕ} (hp : p.Prime) {x : G} (hx : x ^ p = 1) (hx1 : x ≠ 1) :
    Nat.card (Subgroup.zpowers x) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_zpowers, orderOf_eq_prime hx hx1]

omit [Finite G] in
theorem e15c_odd_eq_sq_pow {y : G} (hy : Odd (orderOf y)) :
    y = (y * y) ^ ((orderOf y + 1) / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, (orderOf y + 1) / 2 = k := ⟨_, rfl⟩
  rw [hk]
  have h2 : orderOf y + 1 = 2 * k := by
    obtain ⟨m, hm⟩ := hy
    omega
  calc y = y ^ (orderOf y + 1) := by rw [pow_succ, pow_orderOf_eq_one, one_mul]
    _ = (y * y) ^ k := by rw [h2, pow_mul, pow_two]

theorem exists_pow_two_pow_eq_one_of_odd {D : Subgroup G} {x : G} (hx : x ∈ D)
    (hodd : ∀ y ∈ D, Odd (orderOf y) → y = 1) : ∃ k : ℕ, x ^ (2 ^ k) = 1 := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  have hym : (x ^ (2 ^ k)) ^ m = 1 := by
    rw [← pow_mul, ← hkm, pow_orderOf_eq_one]
  have hodd' : Odd (orderOf (x ^ (2 ^ k))) :=
    hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one hym)
  exact ⟨k, hodd _ (pow_mem hx _) hodd'⟩

omit [Finite G] in
theorem fiveE_orderOf_mul_two {u t : G} (hu : orderOf u = 2) (ht : orderOf t = 2)
    (hcomm : u * t = t * u) (hne : u * t ≠ 1) : orderOf (u * t) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ hne
  have hu2 : u ^ 2 = 1 := by rw [← pow_orderOf_eq_one, hu]
  have ht2 : t ^ 2 = 1 := by rw [← pow_orderOf_eq_one, ht]
  calc (u * t) ^ 2 = u ^ 2 * t ^ 2 := (show Commute u t from hcomm).mul_pow 2
    _ = 1 := by rw [hu2, ht2, one_mul]

omit [Finite G] in
theorem odd_orderOf_of_coprime {O : Subgroup G} (hO : Nat.Coprime 2 (Nat.card O))
    {g : G} (hg : g ∈ O) : Odd (orderOf g) :=
  Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_right (Subgroup.orderOf_dvd_natCard _ hg) hO)

theorem u3_mem_zpowers_of_orderOf_eq {Z : Subgroup G} [IsCyclic Z] {c z : G}
    (hc : c ∈ Z) (hz : z ∈ Z) (hcz : orderOf c = orderOf z) : c ∈ Subgroup.zpowers z := by
  have heq : Subgroup.zpowers (⟨c, hc⟩ : Z) = Subgroup.zpowers ⟨z, hz⟩ :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by
      rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk, Subgroup.orderOf_mk, hcz])
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers (⟨c, hc⟩ : Z))
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

theorem y10x_mem_zpowers_of_orderOf_eq {C : Subgroup G} [IsCyclic C] {y z : G} (hyC : y ∈ C)
    (hzC : z ∈ C) (hord : orderOf y = orderOf z) : z ∈ Subgroup.zpowers y := by
  have heq : Subgroup.zpowers (⟨y, hyC⟩ : C) = Subgroup.zpowers (⟨z, hzC⟩ : C) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk,
      Subgroup.orderOf_mk]
    exact hord
  have hz : (⟨z, hzC⟩ : C) ∈ Subgroup.zpowers (⟨y, hyC⟩ : C) := heq ▸ Subgroup.mem_zpowers _
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact Subgroup.mem_zpowers_iff.2 ⟨n, by simpa using congrArg Subtype.val hn⟩

end

section

variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

theorem orderOf_eq_four_of_sq_q8 (h8 : Nat.card L = 8) (hnab : ∃ x ∈ L, ∃ y ∈ L, x * y ≠ y * x)
    {w : G} (hw : w ∈ L) (hw2 : w * w ≠ 1) : orderOf w = 4 := by
  have hdvd : orderOf w ∣ 8 := h8 ▸ L.orderOf_dvd_natCard hw
  have h1 : orderOf w ≠ 1 := fun h => hw2 (by rw [orderOf_eq_one_iff.1 h, mul_one])
  have h2 : orderOf w ≠ 2 := fun h => hw2 (by rw [← sq, ← h, pow_orderOf_eq_one])
  have h8' : orderOf w ≠ 8 := by
    intro h
    have heq : Subgroup.zpowers w = L :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hw) (by rw [h8, Nat.card_zpowers, h])
    obtain ⟨x, hx, y, hy, hxy⟩ := hnab
    rw [← heq, Subgroup.mem_zpowers_iff] at hx hy
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact hxy (Commute.zpow_zpow_self w m n).eq
  obtain ⟨k, hk⟩ : ∃ k, orderOf w = k := ⟨_, rfl⟩
  rw [hk] at hdvd h1 h2 h8' ⊢
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : k ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases k <;> omega

end

section

variable {G : Type} [Group G] [Finite G] {b : G} {t : G}

omit [Finite G] in
theorem odd_orderOf_conj {t b : G} (hb : Odd (orderOf b)) : Odd (orderOf (t * b * t⁻¹)) := by
  rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
  exact hb

end

section

variable {K : Type} [Group K] [Finite K] {p : ℕ}

theorem exists_zpow_of_card_prime [Fact p.Prime] {A : Subgroup K} (hA : Nat.card A = p)
    {y z : K} (hy : y ∈ A) (hy1 : y ≠ 1) (hz : z ∈ A) : ∃ k : ℤ, y ^ k = z := by
  have hord : orderOf y = p := by
    have h1 : orderOf y ∣ Nat.card A := Subgroup.orderOf_dvd_natCard A hy
    rw [hA] at h1
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 h1 with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hy1
    · exact h
  have hle : Subgroup.zpowers y ≤ A := Subgroup.zpowers_le.2 hy
  have heq : Subgroup.zpowers y = A := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hA, Nat.card_zpowers, hord]
  rw [← heq] at hz
  exact Subgroup.mem_zpowers_iff.1 hz

end

section

variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem inf_zpowers_eq_bot_of_not_mem {P : Subgroup Q} {g : Q} (hg : orderOf g = 3) (hgP : g ∉ P) :
    P ⊓ Subgroup.zpowers g = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hzP, hzg⟩
  rw [Subgroup.mem_bot]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hzg
  have h3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have e := zpow_eq_zpow_emod' (x := g) k h3
  have hr : k % (3 : ℕ) = 0 ∨ k % (3 : ℕ) = 1 ∨ k % (3 : ℕ) = 2 := by omega
  rw [e] at hzP ⊢
  rcases hr with h | h | h
  · rw [h]; simp
  · rw [h] at hzP
    exact absurd (by simpa using hzP) hgP
  · rw [h] at hzP
    refine absurd ?_ hgP
    have h4 : g = (g ^ (2 : ℤ)) ^ (2 : ℤ) := by
      calc g = g ^ 3 * g := by rw [h3, one_mul]
        _ = (g ^ (2 : ℤ)) ^ (2 : ℤ) := by group
    rw [h4]
    exact P.zpow_mem hzP 2

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.GorensteinLyons.LinearUnitaryOuter

public theorem _root_.CFSG.ComponentClassification.GrSLit.L34Sec5S.card_le_two_of_isCyclic_of_sq {C : Type*} [Group C] [Finite C] [IsCyclic C] {H : Subgroup C}
    (hH : ∀ x ∈ H, x * x = 1) : Nat.card H ≤ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Quasithin.A1c.card_le_of_isCyclic_exponent (p := 2) fun c => ?_
  exact Subtype.ext (by rw [Subgroup.coe_pow, pow_two]; exact hH c c.2)

end CFSG.LocalAnalysis.GorensteinLyons.LinearUnitaryOuter

namespace CFSG.BenderSuzuki.PFchapter2

public lemma claim14_prime_card_subgroups_eq_of_common_nontrivial
    {G : Type*} [Group G] [Finite G] (A B : Subgroup G) {p : ℕ}
    (hp : Nat.Prime p) (hAcard : Nat.card A = p)
    (hBcard : Nat.card B = p)
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) (hxne : x ≠ 1) :
    A = B := by
  calc
    A = Subgroup.closure ({x} : Set G) :=
      claim14_prime_card_subgroup_eq_closure_of_mem_ne_one
        A hp hAcard hxA hxne
    _ = B :=
      (claim14_prime_card_subgroup_eq_closure_of_mem_ne_one
        B hp hBcard hxB hxne).symm

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.StandardType.QTwo

public lemma conj_eq_self_of_pow_three {K : Type*} [Group K] {x y : K}
    (hx : x ^ 3 = 1) (hy : orderOf y = 3)
    (h : x * y * x⁻¹ ∈ Subgroup.zpowers y) : x * y * x⁻¹ = y := by
  have hy1 : y ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hy
    norm_num at hy
  have hz1 : x * y * x⁻¹ ≠ 1 := by
    intro h1
    have h2 : y = 1 := by
      have := congrArg (fun t : K => x⁻¹ * t * x) h1
      simpa [mul_assoc] using this
    exact hy1 h2
  rcases eq_or_eq_inv_of_mem_zpowers_of_orderOf_eq_three hy h hz1 with h' | h'
  · exact h'
  · exfalso
    have h2 : x * (x * y * x⁻¹) * x⁻¹ = y := by
      rw [h']
      calc x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ := by group
        _ = y := by rw [h']; simp
    have h3 : x * (x * (x * y * x⁻¹) * x⁻¹) * x⁻¹ = y⁻¹ := by
      rw [h2]
      exact h'
    have h4 : x ^ 3 * y * (x ^ 3)⁻¹ = y⁻¹ := by
      calc x ^ 3 * y * (x ^ 3)⁻¹
          = x * (x * (x * y * x⁻¹) * x⁻¹) * x⁻¹ := by
            rw [pow_three]
            group
        _ = y⁻¹ := h3
    have hy_eq : y = y⁻¹ := by simpa [hx] using h4
    have hy2 : y ^ 2 = 1 := by
      have hyy : y * y = 1 := by
        nth_rewrite 1 [hy_eq]
        exact inv_mul_cancel y
      simpa [sq] using hyy
    have hdvd : orderOf y ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hy2
    rw [hy] at hdvd
    norm_num at hdvd

end CFSG.StandardType.QTwo

namespace CFSG.LocalAnalysis.GorensteinLyons.SteinbergBK
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutator_zpowers_eq_of_noncentral {L : Subgroup G} {z : G}
    (hLz : ⁅L, L⁆ = zpowers z) (hz : orderOf z = 2) {a : G} (haL : a ∈ L)
    (hnc : ∃ y ∈ L, a * y ≠ y * a) : ⁅zpowers a, L⁆ = zpowers z := by
  refine le_antisymm ?_ ?_
  · rw [← hLz]
    exact commutator_mono (zpowers_le.mpr haL) le_rfl
  · obtain ⟨y, hyL, hay⟩ := hnc
    have h1 : ⁅a, y⁆ ∈ ⁅zpowers a, L⁆ := commutator_mem_commutator (mem_zpowers a) hyL
    have h2 : ⁅a, y⁆ ∈ zpowers z := by
      rw [← hLz]
      exact commutator_mem_commutator haL hyL
    rcases ProperTwoGeneratedCore.involution_zpowers_elements hz h2 with h3 | h3
    · exfalso
      apply hay
      rw [commutatorElement_eq_one_iff_mul_comm] at h3
      exact h3
    · rw [zpowers_le, ← h3]
      exact h1

end CFSG.LocalAnalysis.GorensteinLyons.SteinbergBK

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem eq_one_or_eq_of_sq_eq_one [Finite G] {U : Subgroup G} (hU : IsCyclic ↥U)
    {y u : G} (hyU : y ∈ U) (hy : orderOf y = 2) (huU : u ∈ U) (hu : u ^ 2 = 1) :
    u = 1 ∨ u = y := by
  rcases eq_or_ne u 1 with h | h
  · exact Or.inl h
  · refine Or.inr (sec64_unique_inv hU huU hyU ?_ hy)
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hu
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) h
    · exact h2

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.GorensteinLyons
open Subgroup
open scoped commutatorElement IsMulCommutative
variable {P : Type*} [Group P]

public theorem mulAut_apply_eq_of_center_eq {z : P} (hz : center P = zpowers z) (hzo : orderOf z = 2)
    (σ : MulAut P) : σ z = z := by
  have hzc : z ∈ center P := hz ▸ mem_zpowers z
  have hσz : σ z ∈ center P := by
    rw [mem_center_iff]
    intro g
    have h1 := mem_center_iff.mp hzc (σ.symm g)
    calc g * σ z = σ (σ.symm g * z) := by rw [map_mul, MulEquiv.apply_symm_apply]
      _ = σ (z * σ.symm g) := by rw [h1]
      _ = σ z * g := by rw [map_mul, MulEquiv.apply_symm_apply]
  rw [hz] at hσz
  rcases ProperTwoGeneratedCore.involution_zpowers_elements hzo hσz with h | h
  · exfalso
    have : z = 1 := σ.injective (by rw [h, map_one])
    rw [this, orderOf_one] at hzo
    exact absurd hzo (by norm_num)
  · exact h

end CFSG.LocalAnalysis.GorensteinLyons

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem exists_sq_eq_of_isCyclic_two [Finite G] {K : Subgroup G} (hK : IsCyclic K)
    (hK2 : IsPGroup 2 K) {t : G} (htK : t ∈ K) (ht : orderOf t = 2)
    (hne : K ≠ zpowers t) : ∃ u ∈ K, u * u = t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic K := hK
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK2
  have hle : zpowers t ≤ K := zpowers_le.2 htK
  have hn2 : 2 ≤ n := by
    by_contra hc
    push Not at hc
    have h2 : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, ht]
    have hd : Nat.card (zpowers t) ∣ Nat.card K := Subgroup.card_dvd_of_le hle
    rw [h2, hn] at hd
    interval_cases n
    · exact absurd hd (by norm_num)
    · exact hne (eq_of_le_of_card_ge hle (by rw [hn, h2]; norm_num)).symm
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  rw [hn] at hg₀
  refine ⟨((g₀ ^ 2 ^ (n - 2) : K) : G), (g₀ ^ 2 ^ (n - 2)).2, ?_⟩
  rw [← pow_two]
  have hval : (((g₀ ^ 2 ^ (n - 2) : K)) : G) ^ 2 = (((g₀ ^ 2 ^ (n - 1) : K)) : G) := by
    rw [← SubgroupClass.coe_pow, show (g₀ ^ 2 ^ (n - 2)) ^ 2 = g₀ ^ 2 ^ (n - 1) by
      rw [← pow_mul, ← pow_succ, show n - 2 + 1 = n - 1 by omega]]
  rw [hval]
  have hord : orderOf (g₀ ^ 2 ^ (n - 1)) = 2 := by
    rw [orderOf_pow_of_dvd (by positivity) (by rw [hg₀]; exact Nat.pow_dvd_pow 2 (by omega)),
      hg₀, Nat.pow_div (by omega) (by norm_num), show n - (n - 1) = 1 by omega, pow_one]
  have huniq := eq_of_orderOf_two_of_isCyclic (A := K) (x := g₀ ^ 2 ^ (n - 1))
    (y := ⟨t, htK⟩) hord (by rw [Subgroup.orderOf_mk, ht])
  exact congrArg Subtype.val huniq

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.B45Tor
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem eq_zpowers_of_card_eq_prime {p : ℕ} [Fact p.Prime] {K : Subgroup G}
    (hK : Nat.card K = p) {k₀ : G} (hk₀ : k₀ ∈ K) (hk₁ : k₀ ≠ 1) : K = Subgroup.zpowers k₀ := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (Fact.out : p.Prime).ne_zero)
  have hdvd : orderOf k₀ ∣ p := hK ▸ Subgroup.orderOf_dvd_natCard K hk₀
  have ho : orderOf k₀ = p :=
    ((Nat.dvd_prime Fact.out).1 hdvd).resolve_left fun h => hk₁ (orderOf_eq_one_iff.1 h)
  exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hk₀)
    (by rw [hK, Nat.card_zpowers, ho])).symm

end CFSG.Quasithin.B45Tor

namespace CFSG.ComponentClassification.M12Cover.CyclicKernel
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem orderOf_eq_four_of_sq {a t : G} (ha : a ^ 2 = t) (ht : orderOf t = 2) :
    orderOf a = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := a)
    (by rw [pow_one, ha]; exact fun h => by rw [h, orderOf_one] at ht; exact absurd ht (by decide))
    (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, ha, ← ht, pow_orderOf_eq_one])
  rw [h]
  norm_num

end CFSG.ComponentClassification.M12Cover.CyclicKernel

namespace CFSG.ABGTheoremB.TotallyInverted.Sec11
open scoped Pointwise
variable {G : Type} [Group G]

public theorem mem_of_sq_mem {u : G} {X : Subgroup G} (hu : Odd (orderOf u)) (h : u ^ 2 ∈ X) :
    u ∈ X := by
  obtain ⟨m, hm⟩ := exists_pow_sq_eq hu
  rw [← hm]
  exact X.pow_mem h _

end CFSG.ABGTheoremB.TotallyInverted.Sec11
