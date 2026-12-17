module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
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
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.GroupTheory.IndexNormal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.Dihedral`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.Dihedral` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_dihedral_four : Nat.card (DihedralGroup 4) = 8 := by
  rw [DihedralGroup.nat_card]

theorem card_le_four_of_dihedral {n : ℕ} [NeZero n] (E : Subgroup (DihedralGroup n))
    (h2 : ∀ a ∈ E, a * a = 1) : Nat.card E ≤ 4 := by
  classical
  let R : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.r 1)
  have hRcard : Nat.card R = n := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hGcard : Nat.card (DihedralGroup n) = 2 * n := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hRidx : R.index = 2 := by
    have h := Subgroup.card_mul_index R
    rw [hRcard, hGcard] at h
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    nlinarith
  have : R.Normal := Subgroup.normal_of_index_eq_two hRidx
  have h1 : R.relIndex E ∣ 2 := hRidx ▸ Subgroup.relIndex_dvd_index_of_normal R E
  have hE : R.relIndex E * Nat.card (R ⊓ E : Subgroup (DihedralGroup n)) = Nat.card E :=
    Subgroup.relIndex_mul_card R E
  have hbound : Nat.card (R ⊓ E : Subgroup (DihedralGroup n)) ≤ 2 := by
    have hf := IsCyclic.card_pow_eq_one_le (α := R) (n := 2) two_pos
    have hinj : Function.Injective (fun x : (R ⊓ E : Subgroup (DihedralGroup n)) =>
        (⟨⟨x.1, x.2.1⟩, Subtype.ext (by simpa [pow_two] using h2 x.1 x.2.2)⟩ :
          {a : R // a ^ 2 = 1})) := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : {a : R // a ^ 2 = 1} => (z.1 : DihedralGroup n)) hxy)
    have := Nat.card_le_card_of_injective _ hinj
    refine this.trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hf
  have hidx2 : R.relIndex E ≤ 2 := Nat.le_of_dvd two_pos h1
  rw [← hE]
  calc R.relIndex E * Nat.card (R ⊓ E : Subgroup (DihedralGroup n)) ≤ 2 * 2 :=
        Nat.mul_le_mul hidx2 hbound
    _ = 4 := rfl

theorem card_z2d8 : Nat.card (Multiplicative (ZMod 2) × DihedralGroup 4) = 16 := by
  rw [Nat.card_eq_fintype_card]
  decide

open scoped commutatorElement in
open DihedralGroup in
theorem comm_dih (a b : DihedralGroup 4) : ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = r 2 := by
  revert a b
  decide

theorem d8_cube : ∀ d : DihedralGroup 4, d ^ 3 = 1 → d = 1 := by decide

theorem dih4_prod : ∀ x : DihedralGroup 4, ∃ a b : DihedralGroup 4, a * a = 1 ∧ b * b = 1 ∧
    x = a * b := by
  decide

theorem dih_comm : ∀ x y : DihedralGroup 4,
    x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = DihedralGroup.r 2 := by decide +kernel

theorem dih_pow_three_of_odd {g : DihedralGroup 6} (h : Odd (orderOf g)) : g ^ 3 = 1 := by
  have h12 : orderOf g ∣ 3 * 4 := by
    have := orderOf_dvd_natCard g
    rwa [DihedralGroup.nat_card] at this
  have hc : Nat.Coprime (orderOf g) 4 :=
    Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr h)
  exact orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_right h12)

theorem dih_sq : ∀ x : DihedralGroup 4, x * x = 1 ∨ x * x = DihedralGroup.r 2 := by decide +kernel

theorem dihedral_center :
    ∀ q : DihedralGroup 4, (∀ p : DihedralGroup 4, p * q = q * p) →
      q = 1 ∨ q = DihedralGroup.r 2 := by
  decide

open scoped commutatorElement in
open Subgroup in
theorem dihedral_center_le_commutator {n : ℕ} (hn : 4 ∣ n) :
    center (DihedralGroup n) ≤ ⁅(⊤ : Subgroup (DihedralGroup n)), ⊤⁆ := by
  obtain ⟨k, rfl⟩ := hn
  rw [DihedralGroup.center_eq_closure_of_even_ne_two ⟨2 * k, by ring⟩ (by omega), zpowers_le]
  have h1 : ⁅(DihedralGroup.r 1 : DihedralGroup (4 * k)), (DihedralGroup.sr 0 : DihedralGroup
      (4 * k))⁆ = DihedralGroup.r 2 := by
    rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1
    ring
  have h2 : DihedralGroup.r (((4 * k / 2 : ℕ)) : ZMod (4 * k)) = DihedralGroup.r 2 ^ k := by
    rw [DihedralGroup.r_pow, show 4 * k / 2 = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat]
  rw [h2, ← h1]
  exact pow_mem (commutator_mem_commutator (mem_top _) (mem_top _)) k

theorem dihedral_four_center : ∀ x : DihedralGroup 4, (∀ y, x * y = y * x) →
    x = 1 ∨ x = DihedralGroup.r 2 := by decide +kernel

theorem dihedral_four_central_unique :
    ∀ w : DihedralGroup 4, (∀ g : DihedralGroup 4, g * w = w * g) → w ≠ 1 →
      w = DihedralGroup.r 2 := by
  decide

theorem dihedral_four_pow_four : ∀ d : DihedralGroup 4, d ^ 4 = 1 := by decide

theorem dihedral_four_sq : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 = DihedralGroup.r 2 := by decide

theorem dihedral_involution (γ : DihedralGroup 8) (h2 : γ * γ = 1) (h1 : γ ≠ 1) :
    γ = DihedralGroup.r 4 ∨ ∃ i : ZMod 8, γ = DihedralGroup.sr i := by
  revert γ
  decide

theorem dihedral_noncomm {m : ℕ} (hm : 2 ≤ m) :
    (DihedralGroup.r 1 : DihedralGroup (2 ^ m)) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
  intro h
  have h1 : (0 - 1 : ZMod (2 ^ m)) = 0 + 1 := DihedralGroup.sr.inj h
  have h2 : ((2 : ℕ) : ZMod (2 ^ m)) = 0 := by
    have : (2 : ZMod (2 ^ m)) = 0 := by
      have h3 : (0 - 1 : ZMod (2 ^ m)) - (0 + 1) = 0 := by rw [h1, sub_self]
      have h4 : (0 - 1 : ZMod (2 ^ m)) - (0 + 1) = -2 := by ring
      rw [h4, neg_eq_zero] at h3
      exact h3
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem dihedral_not_commutative : ∃ x y : DihedralGroup 4, x * y ≠ y * x := by
  decide

open DihedralGroup in
theorem dihedral_not_commute {n : ℕ} (hn : 3 ≤ n) : (r 1 : DihedralGroup n) * sr 0 ≠ sr 0 * r 1 := by
  intro h
  rw [r_mul_sr, sr_mul_r] at h
  have h1 : (0 : ZMod n) - 1 = 0 + 1 := sr.inj h
  have h2 : (2 : ZMod n) = 0 := by linear_combination -h1
  have h3 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
  have h4 := (ZMod.natCast_eq_zero_iff 2 n).mp h3
  have := Nat.le_of_dvd (by norm_num) h4
  omega

theorem dihedral_two_mul_self : ∀ a : DihedralGroup 2, a * a = 1 := by
  decide

theorem eq_r_half_of_central {M : ℕ} (hM : Even M) (hM2 : M ≠ 2)
    {b : DihedralGroup M} (hb : b ∈ Subgroup.center (DihedralGroup M)) (hb1 : b ≠ 1) :
    b = DihedralGroup.r ((M / 2 : ℕ) : ZMod M) := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two hM hM2] at hb
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  obtain ⟨m, hm⟩ := hM
  have h0 : (m : ZMod M) + (m : ZMod M) = 0 := by
    rw [← Nat.cast_add, ← hm, ZMod.natCast_self]
  rw [show M / 2 = m by omega, DihedralGroup.r_zpow] at hb1 ⊢
  rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exfalso
    apply hb1
    rw [← DihedralGroup.r_zero]
    congr 1
    push_cast
    linear_combination (l : ZMod M) * h0
  · congr 1
    push_cast
    linear_combination (l : ZMod M) * h0

theorem exists_conj_sr_dih {n : ℕ} (hn : n = 4 ∨ n = 6 ∨ n = 8) :
    ∀ i₀ i : ZMod n, i₀.val % 2 = i.val % 2 →
      ∃ w : DihedralGroup n, w * DihedralGroup.sr i₀ * w⁻¹ = DihedralGroup.sr i := by
  rcases hn with rfl | rfl | rfl <;> decide +kernel

theorem exists_eq_sr {m : ℕ} (hm : Odd m) {z : DihedralGroup m}
    (hz2 : z * z = 1) (hz1 : z ≠ 1) : ∃ i, z = DihedralGroup.sr i := by
  cases z with
  | r j =>
    exfalso
    apply hz1
    have h2j : j + j = 0 := by
      have hh : DihedralGroup.r (j + j) = DihedralGroup.r 0 := by
        rw [DihedralGroup.r_mul_r] at hz2
        exact hz2
      exact DihedralGroup.r.inj hh
    rw [(ZMod.add_self_eq_zero_iff_eq_zero hm).1 h2j]
    exact DihedralGroup.r_zero
  | sr j => exact ⟨j, rfl⟩

open Subgroup in
theorem exists_mul_of_dihedral {X : Type*} [Group X] {P : Subgroup X} {n : ℕ}
    (e : P ≃* DihedralGroup n) {p : X} (hp : p ∈ P) :
    ∃ a ∈ P, ∃ b ∈ P, a * a = 1 ∧ b * b = 1 ∧ p = a * b := by
  have hd : e.symm (e ⟨p, hp⟩) = ⟨p, hp⟩ := e.symm_apply_apply _
  have hsr : ∀ i : ZMod n, (e.symm (DihedralGroup.sr i) : X) * e.symm (DihedralGroup.sr i) = 1 :=
    fun i => by rw [← coe_mul, ← map_mul, DihedralGroup.sr_mul_self, map_one, coe_one]
  rcases hde : e ⟨p, hp⟩ with i | i
  · refine ⟨e.symm (DihedralGroup.sr 0), (e.symm _).2, e.symm (DihedralGroup.sr i), (e.symm _).2,
      hsr 0, hsr i, ?_⟩
    rw [← coe_mul, ← map_mul, DihedralGroup.sr_mul_sr, sub_zero, ← hde, hd]
  · refine ⟨e.symm (DihedralGroup.sr i), (e.symm _).2, 1, one_mem _, hsr i, mul_one 1, ?_⟩
    rw [mul_one, ← hde, hd]

open DihedralGroup in
theorem exists_r_of_odd {k : ℕ} {g : DihedralGroup k} (h : Odd (orderOf g)) :
    ∃ i, g = r i := by
  rcases g with i | i
  · exact ⟨i, rfl⟩
  · rw [orderOf_sr] at h
    exact absurd h (by decide)

/-- The rotation subgroup of a nondegenerate finite dihedral group has
index two. -/
public theorem index_zpowers_r_one {n : ℕ} [NeZero n] :
    (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n)).index = 2 := by
  let R : Subgroup (DihedralGroup n) :=
    Subgroup.zpowers (DihedralGroup.r 1)
  have hcardR : Nat.card R = n := by
    dsimp [R]
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hcardD : Nat.card (DihedralGroup n) = 2 * n :=
    DihedralGroup.nat_card
  have hmul := R.index_mul_card
  rw [hcardR, hcardD] at hmul
  have hnpos : 0 < n := Nat.pos_of_neZero n
  apply Nat.eq_of_mul_eq_mul_left hnpos
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul

theorem isCyclic_of_odd_card_dihedralGroup {n : ℕ} (R : Subgroup (DihedralGroup n))
    (hR : Odd (Nat.card R)) : IsCyclic R := by
  have hle : R ≤ Subgroup.zpowers (DihedralGroup.r 1) := by
    intro x hx
    rcases x with i | i
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      exact ⟨k, DihedralGroup.r_one_zpow k⟩
    · exfalso
      have h1 : orderOf (⟨DihedralGroup.sr i, hx⟩ : R) ∣ Nat.card R := orderOf_dvd_natCard _
      rw [Subgroup.orderOf_mk, DihedralGroup.orderOf_sr] at h1
      exact (Nat.not_even_iff_odd.mpr hR) (even_iff_two_dvd.mpr h1)
  have : IsCyclic (R.subgroupOf (Subgroup.zpowers (DihedralGroup.r 1))) := Subgroup.isCyclic _
  exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
    (MulEquiv.surjective _)

theorem isSolvable_dihedralGroup (z : ℕ) [NeZero z] : Group.IsSolvable (DihedralGroup z) := by
  classical
  let R : Subgroup (DihedralGroup z) := Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup z)
  have hRnormal : R.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rcases g with i | i
    · refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      simp [DihedralGroup.r_mul_r]
    · refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
      simp [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr]
  have : IsCyclic R := Subgroup.isCyclic_zpowers _
  let : CommGroup R := IsCyclic.commGroup
  have hRcard : Nat.card R = z := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hQcard : Nat.card (DihedralGroup z ⧸ R) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    rw [DihedralGroup.nat_card, hRcard] at h
    have hz : 0 < z := Nat.pos_of_ne_zero (NeZero.ne z)
    exact (Nat.eq_of_mul_eq_mul_right hz h).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (DihedralGroup z ⧸ R) := isCyclic_of_prime_card hQcard
  let : CommGroup (DihedralGroup z ⧸ R) := IsCyclic.commGroup
  exact Group.isSolvable_of_ker_le_range R.subtype (QuotientGroup.mk' R)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

theorem m4_card_D4 : Nat.card (DihedralGroup 4 × DihedralGroup 4) = 64 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem nat_card_dih : Nat.card (DihedralGroup 3) = 6 := by
  rw [DihedralGroup.nat_card]

theorem nat_card_of_equiv {G : Type*} [Group G] {L : Subgroup G} (e : ↥L ≃* DihedralGroup 3) :
    Nat.card L = 6 := by
  rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]

theorem nonempty_sup_zpowers_mulEquiv_dihedral {G : Type*} [Group G] (C : Subgroup G)
    (hC : IsCyclic C) (w : G) (hw : w ∉ C) (hw2 : w * w = 1)
    (hinv : ∀ c ∈ C, w * c * w⁻¹ = c⁻¹) :
    Nonempty ((C ⊔ Subgroup.zpowers w : Subgroup G) ≃* DihedralGroup (Nat.card C)) := by
  classical
  let e : Multiplicative (ZMod (Nat.card C)) ≃* C := zmodCyclicMulEquiv hC
  let rot : ZMod (Nat.card C) → G := fun i => (e (Multiplicative.ofAdd i) : C)
  have hrot_mem (i : ZMod (Nat.card C)) : rot i ∈ C := (e (Multiplicative.ofAdd i)).property
  have hrot_add (i j : ZMod (Nat.card C)) : rot (i + j) = rot i * rot j :=
    congrArg Subtype.val (e.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have hrot_neg (i : ZMod (Nat.card C)) : rot (-i) = (rot i)⁻¹ :=
    congrArg Subtype.val (e.map_inv (Multiplicative.ofAdd i))
  have hrot_zero : rot 0 = 1 := congrArg Subtype.val e.map_one
  have hw_inv_eq : w⁻¹ = w := (eq_inv_of_mul_eq_one_left hw2).symm
  have hw_mul_rot (i : ZMod (Nat.card C)) : w * rot i = rot (-i) * w := by
    calc w * rot i = (w * rot i * w⁻¹) * w := by rw [hw_inv_eq, mul_assoc, hw2, mul_one]
      _ = (rot i)⁻¹ * w := by rw [hinv (rot i) (hrot_mem i)]
      _ = rot (-i) * w := by rw [hrot_neg]
  have hrot_mul_w (i : ZMod (Nat.card C)) : rot i * w = w * rot (-i) := by
    calc rot i * w = rot (-(-i)) * w := by rw [neg_neg]
      _ = w * rot (-i) := (hw_mul_rot (-i)).symm
  let hom : DihedralGroup (Nat.card C) →* G :=
    { toFun := fun x => match x with
        | DihedralGroup.r i => rot i
        | DihedralGroup.sr i => w * rot i
      map_one' := hrot_zero
      map_mul' := by
        rintro (i | i) (j | j)
        · change rot (i + j) = rot i * rot j
          exact hrot_add i j
        · change w * rot (j - i) = rot i * (w * rot j)
          calc w * rot (j - i) = w * rot (-i + j) := by rw [sub_eq_add_neg, add_comm]
            _ = w * (rot (-i) * rot j) := by rw [hrot_add]
            _ = (w * rot (-i)) * rot j := by rw [mul_assoc]
            _ = (rot i * w) * rot j := by rw [hrot_mul_w]
            _ = rot i * (w * rot j) := by rw [mul_assoc]
        · change w * rot (i + j) = (w * rot i) * rot j
          rw [hrot_add, mul_assoc]
        · change rot (j - i) = (w * rot i) * (w * rot j)
          calc rot (j - i) = rot (-i + j) := by rw [sub_eq_add_neg, add_comm]
            _ = rot (-i) * rot j := hrot_add (-i) j
            _ = (w * w) * (rot (-i) * rot j) := by rw [hw2, one_mul]
            _ = (w * (w * rot (-i))) * rot j := by simp only [mul_assoc]
            _ = (w * (rot i * w)) * rot j := by rw [hrot_mul_w]
            _ = (w * rot i) * (w * rot j) := by simp only [mul_assoc] }
  have hinj : Function.Injective hom := by
    rintro (i | i) (j | j) hij
    · apply congrArg DihedralGroup.r
      change rot i = rot j at hij
      have heq : Multiplicative.ofAdd i = Multiplicative.ofAdd j :=
        e.injective (Subtype.ext hij)
      exact congrArg Multiplicative.toAdd heq
    · exfalso
      apply hw
      change rot i = w * rot j at hij
      have hwrj : w * rot j ∈ C := hij ▸ hrot_mem i
      exact (C.mul_mem_cancel_right (hrot_mem j)).mp hwrj
    · exfalso
      apply hw
      change w * rot i = rot j at hij
      have hwri : w * rot i ∈ C := hij ▸ hrot_mem j
      exact (C.mul_mem_cancel_right (hrot_mem i)).mp hwri
    · apply congrArg DihedralGroup.sr
      change w * rot i = w * rot j at hij
      have heq : Multiplicative.ofAdd i = Multiplicative.ofAdd j :=
        e.injective (Subtype.ext (mul_left_cancel hij))
      exact congrArg Multiplicative.toAdd heq
  have hrange : hom.range = C ⊔ Subgroup.zpowers w := by
    apply le_antisymm
    · rintro x ⟨(i | i), rfl⟩
      · exact Subgroup.mem_sup_left (hrot_mem i)
      · exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers w))
          (Subgroup.mem_sup_left (hrot_mem i))
    · apply sup_le
      · intro c hc
        refine ⟨DihedralGroup.r (Multiplicative.toAdd (e.symm ⟨c, hc⟩)), ?_⟩
        change rot (Multiplicative.toAdd (e.symm ⟨c, hc⟩)) = c
        change ((e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm ⟨c, hc⟩))) : C) : G) = c
        rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
      · rw [Subgroup.zpowers_le]
        refine ⟨DihedralGroup.sr 0, ?_⟩
        change w * rot 0 = w
        rw [hrot_zero, mul_one]
  exact ⟨(MulEquiv.subgroupCongr hrange.symm).trans (MonoidHom.ofInjective hinj).symm⟩

theorem r_two_comm : ∀ d : DihedralGroup 4, d * DihedralGroup.r 2 = DihedralGroup.r 2 * d := by
  decide

theorem r_two_ne_one : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide

theorem sq_eq_one_dihedralTwo : ∀ g : DihedralGroup 2, g ^ 2 = 1 := by decide

open DihedralGroup in
theorem sr_ne_one {n : ℕ} (a : ZMod n) : sr a ≠ 1 := by
  rw [one_def]
  intro h
  cases h

open DihedralGroup in
theorem sr_ne_r {n : ℕ} (a b : ZMod n) : sr a ≠ r b := by
  intro h
  cases h

theorem sr_zero_mul_r_one_mul_inv {k : ℕ} :
    DihedralGroup.sr (0 : ZMod k) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
      (DihedralGroup.r 1)⁻¹ := by
  simp [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r]

section

open DihedralGroup Subgroup
variable {n : ℕ}

theorem card_center_dihedral (hn : 4 ≤ n) (heven : Even n) :
    Nat.card (center (DihedralGroup n)) = 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [DihedralGroup.center_eq_closure_of_even_ne_two heven (by omega), Nat.card_zpowers]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [DihedralGroup.r_pow, DihedralGroup.one_def]
    congr 1
    obtain ⟨m, rfl⟩ := heven
    rw [show (m + m) / 2 = m by omega, ← Nat.cast_mul, show m * 2 = m + m by ring,
      ZMod.natCast_self]
  · rw [DihedralGroup.one_def, ne_eq, DihedralGroup.r.injEq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

end

section

variable {Γ : Type*} [Group Γ]

theorem exists_involution_of_equiv_dihedral {A : Subgroup Γ} {n : ℕ} [NeZero n]
    (e : ↥A ≃* DihedralGroup n) : ∃ u ∈ A, u ^ 2 = 1 ∧ u ≠ 1 := by
  refine ⟨((e.symm (DihedralGroup.sr 0) : ↥A) : Γ), (e.symm (DihedralGroup.sr 0)).2, ?_, ?_⟩
  · have h : e.symm (DihedralGroup.sr 0) ^ 2 = 1 := by
      rw [← map_pow, pow_two, DihedralGroup.sr_mul_self, map_one]
    exact congrArg Subtype.val h
  · intro h1
    have h2 : e.symm (DihedralGroup.sr 0) = 1 := Subtype.ext h1
    have h3 : DihedralGroup.sr (0 : ZMod n) = 1 := by
      have := congrArg e h2
      simpa using this
    rw [DihedralGroup.one_def] at h3
    cases h3

end

section

universe u

theorem card_center : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide), Nat.card_zpowers,
    DihedralGroup.orderOf_r]
  rfl

theorem card_center_prod :
    Nat.card ↥(Subgroup.center (DihedralGroup 4 × DihedralGroup 4)) = 4 := by
  rw [Subgroup.center_prod, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide), Nat.card_zpowers]
  have : orderOf (DihedralGroup.r ((4 / 2 : ℕ) : ZMod 4)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [this]

theorem center_dihedral_four (x : DihedralGroup 4) :
    x ∈ Subgroup.center (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2 := by
  revert x; decide +kernel

open scoped commutatorElement in
open Subgroup DihedralGroup in
theorem closure_sr : ∀ g : DihedralGroup 4,
    g ∈ Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 4)) := by
  intro g
  have h0 : (sr 0 : DihedralGroup 4) ∈ Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (by simp)
  have h1 : (sr 1 : DihedralGroup 4) ∈ Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (by simp)
  set S := Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 4))
  have hr1 : (r 1 : DihedralGroup 4) ∈ S := by
    have : (r 1 : DihedralGroup 4) = sr 0 * sr 1 := by decide
    rw [this]; exact S.mul_mem h0 h1
  have hr2 : (r 2 : DihedralGroup 4) ∈ S := by
    have : (r 2 : DihedralGroup 4) = r 1 * r 1 := by decide
    rw [this]; exact S.mul_mem hr1 hr1
  have hr3 : (r 3 : DihedralGroup 4) ∈ S := by
    have : (r 3 : DihedralGroup 4) = r 2 * r 1 := by decide
    rw [this]; exact S.mul_mem hr2 hr1
  have hr0 : (r 0 : DihedralGroup 4) ∈ S := by
    have : (r 0 : DihedralGroup 4) = 1 := by decide
    rw [this]; exact S.one_mem
  have hs2 : (sr 2 : DihedralGroup 4) ∈ S := by
    have : (sr 2 : DihedralGroup 4) = sr 0 * r 2 := by decide
    rw [this]; exact S.mul_mem h0 hr2
  have hs3 : (sr 3 : DihedralGroup 4) ∈ S := by
    have : (sr 3 : DihedralGroup 4) = sr 0 * r 3 := by decide
    rw [this]; exact S.mul_mem h0 hr3
  rcases g with i | i
  · fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
  · fin_cases i
    · exact h0
    · exact h1
    · exact hs2
    · exact hs3

theorem closure_sr_eq_top (n : ℕ) [NeZero n] :
    Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) = ⊤ := by
  rw [eq_top_iff]
  have h0 : (DihedralGroup.sr 0 : DihedralGroup n) ∈
      Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) :=
    Subgroup.subset_closure (by simp)
  have h1 : (DihedralGroup.sr 1 : DihedralGroup n) ∈
      Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) :=
    Subgroup.subset_closure (by simp)
  have hr1 : (DihedralGroup.r 1 : DihedralGroup n) ∈
      Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) := by
    have := Subgroup.mul_mem _ h0 h1
    simpa [DihedralGroup.sr_mul_sr] using this
  have hr : ∀ k : ZMod n, (DihedralGroup.r k : DihedralGroup n) ∈
      Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) := by
    intro k
    have := Subgroup.pow_mem _ hr1 k.val
    rwa [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at this
  intro g _
  cases g with
  | r k => exact hr k
  | sr k =>
    have := Subgroup.mul_mem _ h0 (hr k)
    simpa using this

open DihedralGroup in
theorem dihedralGroup_three_eq_one_of_forall_commute (d : DihedralGroup 3) (h : ∀ e : DihedralGroup 3, d * e = e * d) :
    d = 1 := by
  revert d; decide

theorem dihedralGroup_two_mul_comm : ∀ a b : DihedralGroup 2, a * b = b * a := by
  decide

open scoped BigOperators in
open scoped commutatorElement in
open scoped Pointwise in
open DihedralGroup in
/-- In the dihedral model `D_n` (`n = 2^m`), any element outside the rotation
subgroup `⟨r 1⟩` inverts every rotation. -/
lemma dihedral_conj_rotate_inv (n : ℕ) [NeZero n] {w x : DihedralGroup n}
    (hw : w ∉ Subgroup.zpowers (r 1 : DihedralGroup n))
    (hx : x ∈ Subgroup.zpowers (r 1 : DihedralGroup n)) :
    w * x * w⁻¹ = x⁻¹ := by
  rcases x with ⟨b⟩ | ⟨b⟩
  · -- x = r b
    rcases w with ⟨i⟩ | ⟨i⟩
    · -- w = r i ∈ ⟨r 1⟩: contradiction
      exfalso
      exact hw (by
        refine (Subgroup.mem_zpowers_iff).2 ?_
        refine ⟨(i.val : ℤ), ?_⟩
        rw [r_one_zpow]
        congr 1
        simp)
    · -- w = sr i inverts r b
      rw [sr_mul_r, inv_sr, sr_mul_sr, inv_r]
      congr 1
      abel
  · -- x = sr b ∉ ⟨r 1⟩: contradiction
    have hnot : sr b ∉ Subgroup.zpowers (r 1 : DihedralGroup n) := by
      intro h
      rcases (Subgroup.mem_zpowers_iff.mp h) with ⟨k, hk⟩
      rw [r_one_zpow] at hk
      cases hk
    exfalso
    exact hnot hx

lemma dihedral_r_half_ne_one {m : ℕ} (hm : 1 ≤ m) :
    DihedralGroup.r ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) ≠ 1 := by
  intro h
  have hinj : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
    apply DihedralGroup.r.inj
    rw [DihedralGroup.one_def] at h
    exact h
  have hval : (((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)).val = 0) :=
    (ZMod.val_eq_zero _).mpr hinj
  rw [ZMod.val_natCast] at hval
  have hdvd : 2 ^ m ∣ 2 ^ (m - 1) := Nat.dvd_iff_mod_eq_zero.mpr hval
  have hlt : 2 ^ (m - 1) < 2 ^ m :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : m - 1 < m)
  exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos (by norm_num : 0 < 2) (m - 1)) hdvd)) hlt

theorem dihedral_rotation_cyclic_index_two (m : ℕ) (_hm : 1 ≤ m) :
    IsCyclic (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m))) ∧
      (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m))).index = 2 := by
  refine ⟨Subgroup.isCyclic_zpowers _, ?_⟩
  have hcard :=
    (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m))).card_mul_index
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, DihedralGroup.nat_card] at hcard
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  rw [show 2 * 2 ^ m = 2 ^ m * 2 from Nat.mul_comm 2 (2 ^ m)] at hcard
  exact Nat.mul_left_cancel hpos hcard

open scoped BigOperators in
open scoped commutatorElement in
open scoped Pointwise in
open DihedralGroup in
/-- The parity contradiction: `r 1 ∈ ⟨r (b − a)⟩ ≤ ⟨r 2⟩` forces
`n = orderOf (r 1) ∣ orderOf (r 2) ≤ n/2 < n`. -/
lemma dihedral_sr_not_conj_of_rotation_sq (n : ℕ) [NeZero n] (hn2 : 2 ∣ n)
    {a b : ZMod n}
    (hgen : (r 1 : DihedralGroup n) ∈ Subgroup.zpowers (r (b - a) : DihedralGroup n))
    (hmem : (r (b - a) : DihedralGroup n) ∈ Subgroup.zpowers (r 2 : DihedralGroup n)) :
    False := by
  have hdvd1 : orderOf (r 1 : DihedralGroup n) ∣ orderOf (r (b - a) : DihedralGroup n) :=
    orderOf_dvd_of_mem_zpowers hgen
  have hdvd2 : orderOf (r (b - a) : DihedralGroup n) ∣ orderOf (r 2 : DihedralGroup n) :=
    orderOf_dvd_of_mem_zpowers hmem
  have hle1 : n ≤ orderOf (r (b - a) : DihedralGroup n) :=
    orderOf_r_one.symm.trans_le (Nat.le_of_dvd (orderOf_pos _) hdvd1)
  have hord2 : orderOf (r 2 : DihedralGroup n) ≤ n / 2 := by
    have hpow : (r 2 : DihedralGroup n) ^ (n / 2) = 1 := by
      rw [r_pow]
      have h2 : 2 * (n / 2) = n := Nat.mul_div_cancel' hn2
      have h3 : (2 : ZMod n) * ((n / 2 : ℕ) : ZMod n) = 0 := by
        norm_cast
        rw [h2]
        exact ZMod.natCast_self n
      rw [h3]
      rfl
    have h2le : 2 ≤ n := by
      have hn0 : 0 < n := NeZero.pos n
      omega
    have hdiv : 0 < n / 2 := by
      omega
    exact Nat.le_of_dvd hdiv (orderOf_dvd_of_pow_eq_one hpow)
  have hle2 : orderOf (r (b - a) : DihedralGroup n) ≤ orderOf (r 2 : DihedralGroup n) :=
    Nat.le_of_dvd (orderOf_pos _) hdvd2
  have hle : n ≤ n / 2 := le_trans hle1 (le_trans hle2 hord2)
  exact (Nat.not_lt_of_ge hle) (Nat.div_lt_self (NeZero.pos n) (by norm_num))

theorem exists_r_of_two_lt_orderOf {n : ℕ} {g : DihedralGroup n} (h : 2 < orderOf g) :
    ∃ i, g = DihedralGroup.r i := by
  rcases g with i | i
  · exact ⟨i, rfl⟩
  · rw [DihedralGroup.orderOf_sr] at h
    omega

open scoped BigOperators in
open scoped commutatorElement in
open scoped Pointwise in
open DihedralGroup in
/-- Every rotation `r a` lies in `⟨r 1⟩`. -/
lemma mem_r_one_zpowers (n : ℕ) [NeZero n] (a : ZMod n) :
    (r a : DihedralGroup n) ∈ Subgroup.zpowers (r 1 : DihedralGroup n) := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(a.val : ℤ), ?_⟩
  rw [r_zpow]
  congr 1
  rw [Int.cast_natCast]
  rw [ZMod.natCast_zmod_val a]
  simp

open scoped Pointwise in
theorem nonempty_mulEquiv_dihedralGroup_of_cyclic_reflection
    {G : Type u} [Group G] [Finite G]
    (C : Subgroup G) (hC : IsCyclic C) (w : G)
    (hw_not_mem : w ∉ C) (hw_sq : w * w = 1)
    (hw_inv : ∀ c : G, c ∈ C → w * c * w⁻¹ = c⁻¹)
    (hindex : C.index = 2) :
    Nonempty (G ≃* DihedralGroup (Nat.card C)) := by
  classical
  let e : Multiplicative (ZMod (Nat.card C)) ≃* C :=
    zmodCyclicMulEquiv hC
  let rot : ZMod (Nat.card C) → G := fun i =>
    (e (Multiplicative.ofAdd i) : C)
  have hrot_mem (i : ZMod (Nat.card C)) : rot i ∈ C :=
    (e (Multiplicative.ofAdd i)).property
  have hrot_add (i j : ZMod (Nat.card C)) :
      rot (i + j) = rot i * rot j := by
    exact congrArg Subtype.val (e.map_mul
      (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have hrot_neg (i : ZMod (Nat.card C)) :
      rot (-i) = (rot i)⁻¹ := by
    exact congrArg Subtype.val (e.map_inv (Multiplicative.ofAdd i))
  have hrot_zero : rot 0 = 1 := by
    exact congrArg Subtype.val e.map_one
  have hw_inv_eq : w⁻¹ = w :=
    (eq_inv_of_mul_eq_one_left hw_sq).symm
  have hw_mul_rot (i : ZMod (Nat.card C)) :
      w * rot i = rot (-i) * w := by
    calc
      w * rot i = (w * rot i * w⁻¹) * w := by
        rw [hw_inv_eq, mul_assoc, hw_sq, mul_one]
      _ = (rot i)⁻¹ * w := by rw [hw_inv (rot i) (hrot_mem i)]
      _ = rot (-i) * w := by rw [hrot_neg]
  have hrot_mul_w (i : ZMod (Nat.card C)) :
      rot i * w = w * rot (-i) := by
    calc
      rot i * w = rot (-(-i)) * w := by rw [neg_neg]
      _ = w * rot (-i) := (hw_mul_rot (-i)).symm
  let hom : DihedralGroup (Nat.card C) →* G :=
    { toFun := fun x => match x with
        | DihedralGroup.r i => rot i
        | DihedralGroup.sr i => w * rot i
      map_one' := hrot_zero
      map_mul' := by
        rintro (i | i) (j | j)
        · change rot (i + j) = rot i * rot j
          exact hrot_add i j
        · change w * rot (j - i) = rot i * (w * rot j)
          calc
            w * rot (j - i) = w * rot (-i + j) := by
              rw [sub_eq_add_neg, add_comm]
            _ = w * (rot (-i) * rot j) := by rw [hrot_add]
            _ = (w * rot (-i)) * rot j := by rw [mul_assoc]
            _ = (rot i * w) * rot j := by rw [hrot_mul_w]
            _ = rot i * (w * rot j) := by rw [mul_assoc]
        · change w * rot (i + j) = (w * rot i) * rot j
          rw [hrot_add, mul_assoc]
        · change rot (j - i) = (w * rot i) * (w * rot j)
          calc
            rot (j - i) = rot (-i + j) := by
              rw [sub_eq_add_neg, add_comm]
            _ = rot (-i) * rot j := hrot_add (-i) j
            _ = (w * rot i) * (w * rot j) := by
              calc
                rot (-i) * rot j = (w * w) * (rot (-i) * rot j) := by
                  rw [hw_sq, one_mul]
                _ = (w * (w * rot (-i))) * rot j := by
                  simp only [mul_assoc]
                _ = (w * (rot i * w)) * rot j := by
                  rw [hrot_mul_w]
                _ = (w * rot i) * (w * rot j) := by
                  simp only [mul_assoc] }
  have hhom_injective : Function.Injective hom := by
    rintro (i | i) (j | j) hij
    · apply congrArg DihedralGroup.r
      change rot i = rot j at hij
      have heq : Multiplicative.ofAdd i = Multiplicative.ofAdd j := by
        apply e.injective
        apply Subtype.ext
        exact hij
      exact congrArg Multiplicative.toAdd heq
    · exfalso
      apply hw_not_mem
      change rot i = w * rot j at hij
      have hwrj : w * rot j ∈ C := by
        rw [← hij]
        exact hrot_mem i
      exact (C.mul_mem_cancel_right (hrot_mem j)).mp hwrj
    · exfalso
      apply hw_not_mem
      change w * rot i = rot j at hij
      have hwri : w * rot i ∈ C := by
        rw [hij]
        exact hrot_mem j
      exact (C.mul_mem_cancel_right (hrot_mem i)).mp hwri
    · apply congrArg DihedralGroup.sr
      change w * rot i = w * rot j at hij
      have heq : Multiplicative.ofAdd i = Multiplicative.ofAdd j := by
        apply e.injective
        apply Subtype.ext
        exact mul_left_cancel hij
      exact congrArg Multiplicative.toAdd heq
  have hhom_surjective : Function.Surjective hom := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      refine ⟨DihedralGroup.r i.toAdd, ?_⟩
      exact congrArg Subtype.val hi
    · have hxw : w * x ∈ C := by
        rw [Subgroup.mul_mem_iff_of_index_two hindex]
        simp [hw_not_mem, hx]
      obtain ⟨i, hi⟩ := e.surjective ⟨w * x, hxw⟩
      refine ⟨DihedralGroup.sr i.toAdd, ?_⟩
      change w * rot i.toAdd = x
      have hi' : rot i.toAdd = w * x := congrArg Subtype.val hi
      rw [hi', ← mul_assoc, hw_sq, one_mul]
  exact ⟨(MulEquiv.ofBijective hom
    ⟨hhom_injective, hhom_surjective⟩).symm⟩

theorem not_comm :
    ¬ ∀ x y : Multiplicative (ZMod 2) × DihedralGroup 4, x * y = y * x := by
  decide

theorem rotFst_GA1_normal :
    ∀ (g : DihedralGroup 3 × DihedralGroup 3) (i : ZMod 3),
      ∃ j : ZMod 3, g * (DihedralGroup.r i, 1) * g⁻¹ = (DihedralGroup.r j, 1) := by
  decide +kernel

theorem rotSnd_GA1_normal :
    ∀ (g : DihedralGroup 3 × DihedralGroup 3) (i : ZMod 3),
      ∃ j : ZMod 3, g * (1, DihedralGroup.r i) * g⁻¹ = (1, DihedralGroup.r j) := by
  decide +kernel

theorem rot_cube_GA1 : ∀ i : ZMod 3, (DihedralGroup.r i : DihedralGroup 3) ^ 3 = 1 := by
  decide +kernel

theorem z2_dihedral_pow_four (x : Multiplicative (ZMod 2) × DihedralGroup 4) : x ^ 4 = 1 := by
  revert x
  decide

section

open Subgroup
variable {X : Type*} [Group X]

theorem card_centralizer_eq_of_mulEquiv {u : X}
    (e : ↥(centralizer ({u} : Set X)) ≃* DihedralGroup 4 × Equiv.Perm (Fin 5)) :
    Nat.card ↥(centralizer ({u} : Set X)) = 960 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, DihedralGroup.nat_card, Nat.card_perm, Nat.card_fin]
  norm_num [Nat.factorial]

end

end

end CFSG
