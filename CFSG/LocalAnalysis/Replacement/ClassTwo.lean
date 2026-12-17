module

public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG

namespace GlaubermanReplacement

open Subgroup
open scoped commutatorElement IsMulCommutative

section Pairing

variable {V C : Type*} [Group V] [CommGroup C]

private theorem pairing_sq_eq_one (β : V →* V →* C) (hβ : ∀ v, β v v = 1) {X Y : V →* V}
    (hXY : ∀ v, X (Y v) = Y (X v)) (hX : ∀ v w, β (X v) (X w) = β v w)
    (hY : ∀ v w, β (Y v) (Y w) = β v w) {v u w z : V} (hu : X v = u * v) (hw : Y v = w * v)
    (hz : X w = z * w) (hXz : X z = z) (hYz : Y z = z) : β u w ^ 2 = 1 := by
  have hanti : β u w * β w u = 1 := by simpa [hβ] using hβ (u * w)
  have huz : β u z = 1 := by simpa [hu, hXz] using hX v z
  have hwz : β w z = 1 := by simpa [hw, hYz] using hY v z
  have hYu : Y u = z * w * u * w⁻¹ := by
    have h := hXY v
    rw [hw, hu, map_mul, map_mul, hz, hu, hw] at h
    calc Y u = Y u * (w * v) * (w * v)⁻¹ := by group
      _ = z * w * u * w⁻¹ := by rw [← h]; group
  have h₁ : β u w * β v z = 1 :=
    mul_eq_right.1 (by simpa [hu, hz, huz, mul_assoc] using hX v w)
  have h₂ : β w u * β v z = 1 :=
    mul_eq_right.1 (by simpa [hw, hYu, hβ, hwz, mul_assoc] using hY v u)
  rw [sq]
  nth_rw 2 [mul_right_cancel (h₁.trans h₂.symm)]
  exact hanti

end Pairing

section ClassTwo

variable {B : Type*} [Group B]

@[expose] def commutatorPairing (h : commutator B ≤ center B) : B →* B →* center B :=
  have hmem (u v : B) : ⁅u, v⁆ ∈ center B :=
    h (commutator_mem_commutator (mem_top u) (mem_top v))
  have hconj (u v g : B) : g * ⁅u, v⁆ * g⁻¹ = ⁅u, v⁆ := by
    rw [mem_center_iff.1 (hmem u v) g, mul_inv_cancel_right]
  have hr (u v w : B) : ⁅u, v * w⁆ = ⁅u, v⁆ * ⁅u, w⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc, ← mul_assoc v, hconj]
  have hl (u v w : B) : ⁅u * v, w⁆ = ⁅u, w⁆ * ⁅v, w⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul, hconj, mem_center_iff.1 (hmem u w)]
  MonoidHom.mk' (fun u ↦ MonoidHom.mk' (fun v ↦ ⟨⁅u, v⁆, hmem u v⟩) fun v w ↦
      Subtype.ext (hr u v w))
    fun u v ↦ MonoidHom.ext fun w ↦ Subtype.ext (hl u v w)

@[simp]
theorem coe_commutatorPairing_apply (h : commutator B ≤ center B) (u v : B) :
    (commutatorPairing h u v : B) = ⁅u, v⁆ :=
  rfl

theorem commute_of_commutator_le_center {p : ℕ} (hp : Odd p) (hB : IsPGroup p B)
    (hclass : commutator B ≤ center B) {X Y : B →* B} (hXY : ∀ v, X (Y v) = Y (X v))
    (hX : ∀ c ∈ commutator B, X c = c) (hY : ∀ c ∈ commutator B, Y c = c) {b u w z : B}
    (hu : X b = u * b) (hw : Y b = w * b) (hz : X w = z * w) (hXz : X z = z) (hYz : Y z = z) :
    Commute u w := by
  have hinv {F : B →* B} (hF : ∀ c ∈ commutator B, F c = c) (v w : B) :
      commutatorPairing hclass (F v) (F w) = commutatorPairing hclass v w := by
    ext
    simpa [map_commutatorElement] using hF _ (commutator_mem_commutator (mem_top v) (mem_top w))
  have hsq := pairing_sq_eq_one (commutatorPairing hclass) (fun v ↦ by ext; simp) hXY
    (hinv hX) (hinv hY) hu hw hz hXz hYz
  have hsq' : ⁅u, w⁆ ^ 2 = 1 := by simpa using congrArg Subtype.val hsq
  rw [← commutatorElement_eq_one_iff_commute, ← orderOf_eq_one_iff]
  exact (hB.orderOf_coprime hp.coprime_two_right _).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hsq')

end ClassTwo

section MutuallyNormalizing

variable {G : Type*} [Group G] {A D : Subgroup G}

private theorem commutator_sup_le_left [IsMulCommutative D] (hDA : D ≤ normalizer A) :
    ⁅A ⊔ D, A ⊔ D⁆ ≤ A := by
  have : (A.subgroupOf (A ⊔ D)).Normal :=
    (normal_subgroupOf_iff_le_normalizer le_sup_left).2 (sup_le le_normalizer hDA)
  have hsup : A.subgroupOf (A ⊔ D) ⊔ D.subgroupOf (A ⊔ D) = ⊤ := by
    rw [← subgroupOf_sup le_sup_left le_sup_right, subgroupOf_self (A ⊔ D)]
  rw [← map_subtype_commutator]
  refine (map_mono <|
    Normal.commutator_le_of_self_sup_commutative_eq_top (H := D.subgroupOf (A ⊔ D)) hsup).trans ?_
  rw [subgroupOf_map_subtype]
  exact inf_le_left

theorem commutator_sup_le_inf [IsMulCommutative A] [IsMulCommutative D]
    (hAD : A ≤ normalizer D) (hDA : D ≤ normalizer A) : ⁅A ⊔ D, A ⊔ D⁆ ≤ A ⊓ D :=
  le_inf (commutator_sup_le_left hDA) (sup_comm A D ▸ commutator_sup_le_left hAD)

theorem inf_le_centralizer_sup [IsMulCommutative A] [IsMulCommutative D] :
    A ⊓ D ≤ centralizer (A ⊔ D : Subgroup G) :=
  le_centralizer_iff.2 <| sup_le (le_centralizer_iff.1 (inf_le_left.trans (le_centralizer A)))
    (le_centralizer_iff.1 (inf_le_right.trans (le_centralizer D)))

end MutuallyNormalizing

end GlaubermanReplacement

end CFSG

end

namespace CFSG
universe v

public theorem exists_pow_three_lift_of_surj {L L0 : Type} [Group L] [Group L0] (c : L →* L0)
    (hc_surj : Function.Surjective c) (hc_two : IsPGroup 2 c.ker) {v : L0} (hv : v ^ 3 = 1) :
    ∃ t : L, t ^ 3 = 1 ∧ c t = v := by
  obtain ⟨t₀, rfl⟩ := hc_surj v
  have hk : t₀ ^ 3 ∈ c.ker := by
    rw [MonoidHom.mem_ker, map_pow, hv]
  obtain ⟨a, ha⟩ := hc_two.exists_pow_pow_eq_one ⟨t₀ ^ 3, hk⟩
  have ha' : t₀ ^ (3 * 2 ^ a) = 1 := by
    have h1 := congrArg Subtype.val ha
    simpa [Subgroup.coe_pow, pow_mul] using h1
  have h4 : 4 ^ a % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  refine ⟨t₀ ^ (4 ^ a), ?_, ?_⟩
  · rw [← pow_mul,
      show 4 ^ a * 3 = (3 * 2 ^ a) * 2 ^ a by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
        ring,
      pow_mul, ha', one_pow]
  · rw [map_pow, pow_eq_pow_mod (4 ^ a) hv, h4, pow_one]

end CFSG

namespace CFSG.Quasithin.SBc11
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.s8_exists_fixed {X E : Subgroup G} (hX : IsPGroup 2 X)
    (hXE : X ≤ Subgroup.normalizer (E : Set G)) (hcard : 2 ∣ Nat.card E) :
    ∃ w ∈ E, w ≠ 1 ∧ ∀ x ∈ X, x * w * x⁻¹ = w := by
  have hconj : ∀ x ∈ X, ∀ e ∈ E, x * e * x⁻¹ ∈ E := fun x hx e he =>
    (Subgroup.mem_normalizer_iff.mp (hXE hx) e).mp he
  let _ : MulAction X E :=
    { smul := fun x e => ⟨x * e * x⁻¹, hconj x x.2 e e.2⟩
      one_smul := fun e => Subtype.ext (by
        show ((1 : X) : G) * e * ((1 : X) : G)⁻¹ = e
        simp)
      mul_smul := fun x y e => Subtype.ext (by
        show ((x * y : X) : G) * e * ((x * y : X) : G)⁻¹ = x * (y * e * y⁻¹) * (x : G)⁻¹
        simp [mul_assoc]) }
  have h0 : (1 : E) ∈ MulAction.fixedPoints X E := by
    rw [MulAction.mem_fixedPoints]
    intro x
    exact Subtype.ext (by
      show (x : G) * 1 * (x : G)⁻¹ = 1
      simp)
  obtain ⟨b, hb, hb1⟩ := hX.exists_fixed_point_of_prime_dvd_card_of_fixed_point E hcard h0
  refine ⟨b, b.2, fun h => hb1 (Subtype.ext h.symm), fun x hx => ?_⟩
  exact congrArg Subtype.val (MulAction.mem_fixedPoints.mp hb ⟨x, hx⟩)

end CFSG.Quasithin.SBc11

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem eq_one_of_mem_two_three {P Q : Subgroup G} (hP : IsPGroup 3 P)
    (hQ : IsPGroup 2 Q) {x : G} (hxP : x ∈ P) (hxQ : x ∈ Q) : x = 1 := by
  obtain ⟨a, ha⟩ := hP ⟨x, hxP⟩
  obtain ⟨b, hb⟩ := hQ ⟨x, hxQ⟩
  have h1 : x ^ 3 ^ a = 1 := by simpa using congrArg Subtype.val ha
  have h2 : x ^ 2 ^ b = 1 := by simpa using congrArg Subtype.val hb
  have hd : orderOf x ∣ Nat.gcd (3 ^ a) (2 ^ b) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  have hcop : Nat.gcd (3 ^ a) (2 ^ b) = 1 := Nat.Coprime.pow _ _ (by norm_num)
  rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at hd
  exact hd

end CFSG

namespace CFSG.Quasithin.H13.U3.GC137

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.Hering214.center_eq_bot_of_simple_of_not_prime {Q : Type} [Group Q] [Finite Q] (hs : IsSimpleGroup Q)
    (hc : ¬ (Nat.card Q).Prime) : Subgroup.center Q = ⊥ := by
  have : (Subgroup.center Q).Normal := inferInstance
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
  · exact h
  · exfalso
    have hcomm : IsMulCommutative Q := ⟨⟨fun a b => by
      have ha : a ∈ Subgroup.center Q := by rw [h]; trivial
      exact ((Subgroup.mem_center_iff.1 ha) b).symm⟩⟩
    let : CommGroup Q :=
      { (inferInstance : Group Q) with mul_comm := fun a b => hcomm.is_comm.comm a b }
    exact hc IsSimpleGroup.prime_card

end CFSG.Quasithin.H13.U3.GC137

namespace CFSG.LocalAnalysis.RankThreeUC.S15.KListI1Proof

end CFSG.LocalAnalysis.RankThreeUC.S15.KListI1Proof

namespace CFSG.EvenSporadicStandard.Induction.Hyp

public theorem _root_.CFSG.Quasithin.exists_mul_ne_of_isSimpleGroup_of_not_prime {X : Type} [Group X] (hs : IsSimpleGroup X)
    (hp : ¬ (Nat.card X).Prime) : ∃ a b : X, a * b ≠ b * a := by
  by_contra hc
  push Not at hc
  let _ : CommGroup X := { (inferInstance : Group X) with mul_comm := hc }
  exact hp (IsSimpleGroup.prime_card (α := X))

end CFSG.EvenSporadicStandard.Induction.Hyp

namespace CFSG.Quasithin.H13.A7
open Subgroup
variable {G : Type} [Group G]

public theorem mem_of_odd_two_pow {H : Subgroup G} {y : G} (hy : orderOf y ≠ 0)
    (hodd : ∀ m : ℕ, Odd (orderOf (y ^ m)) → y ^ m ∈ H)
    (htwo : ∀ m k : ℕ, (y ^ m) ^ 2 ^ k = 1 → y ^ m ∈ H) : y ∈ H := by
  obtain ⟨e, o, ho, hord⟩ := Nat.exists_eq_two_pow_mul_odd hy
  have h1 : y ^ 2 ^ e ∈ H := by
    apply hodd
    have hd : orderOf (y ^ 2 ^ e) ∣ o :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← hord, pow_orderOf_eq_one])
    exact ho.of_dvd_nat hd
  have h2 : y ^ o ∈ H := htwo o e (by rw [← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one])
  have hab : Nat.Coprime (2 ^ e) o := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr ho)
  have h := Nat.gcd_eq_gcd_ab (2 ^ e) o
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have hy' : y = (y ^ 2 ^ e) ^ (Nat.gcdA (2 ^ e) o) * (y ^ o) ^ (Nat.gcdB (2 ^ e) o) := by
    rw [← zpow_natCast y (2 ^ e), ← zpow_natCast y o, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h,
      zpow_one]
  rw [hy']
  exact H.mul_mem (H.zpow_mem h1 _) (H.zpow_mem h2 _)

end CFSG.Quasithin.H13.A7

namespace CFSG.SeitzReduction.RankOne
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem normalizer_ne_top_of_isPGroup_two [IsSimpleGroup G] (hnab : ∃ a b : G, a * b ≠ b * a)
    {V : Subgroup G} (hV2 : IsPGroup 2 V) (hV1 : V ≠ ⊥) : normalizer (V : Set G) ≠ ⊤ := by
  intro htop
  have hVn : V.Normal := normalizer_eq_top_iff.mp htop
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal V with h | h
  · exact hV1 h
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hG2 : IsPGroup 2 G := by
      rw [h] at hV2
      exact hV2.of_equiv Subgroup.topEquiv
    have hZ : Subgroup.center G ≠ ⊥ :=
      (Subgroup.nontrivial_iff_ne_bot _).mp hG2.center_nontrivial
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h' | h'
    · exact hZ h'
    · obtain ⟨a, b, hab⟩ := hnab
      have hb : b ∈ Subgroup.center G := by rw [h']; exact mem_top b
      exact hab (Subgroup.mem_center_iff.mp hb a)

end CFSG.SeitzReduction.RankOne

namespace CFSG

public theorem eq_of_card_nine {G : Type*} [Group G] {E H : Subgroup G} (hE9 : Nat.card E = 9)
    (hHE : H ≤ E) {a b : G} (ha : a ∈ H) (ha3 : orderOf a = 3) (hb : b ∈ H)
    (hba : b ∉ Subgroup.zpowers a) : H = E := by
  have hEfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE9]; norm_num)
  have hHdvd : Nat.card H ∣ 9 := hE9 ▸ Subgroup.card_dvd_of_le hHE
  have hHfin : Finite H := Nat.finite_of_card_ne_zero fun h0 => by
    rw [h0] at hHdvd
    norm_num at hHdvd
  have haH : Subgroup.zpowers a ≤ H := Subgroup.zpowers_le.mpr ha
  have h3 : 3 ∣ Nat.card H := by
    rw [← ha3, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le haH
  have hne : Nat.card H ≠ 3 := by
    intro h3'
    apply hba
    have : Subgroup.zpowers a = H :=
      Subgroup.eq_of_le_of_card_ge haH (by rw [h3', Nat.card_zpowers, ha3])
    rw [this]
    exact hb
  have h9 : Nat.card H = 9 := by
    obtain ⟨i, hi, hHi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show Nat.card H ∣ 3 ^ 2 by simpa using hHdvd)
    interval_cases i
    · rw [hHi] at h3
      norm_num at h3
    · exact absurd (by simpa using hHi) hne
    · rw [hHi]
      norm_num
  exact Subgroup.eq_of_le_of_card_ge hHE (by rw [hE9, h9])

end CFSG

namespace CFSG.Quasithin.H13.F431.BN
variable {X : Type*} [Group X]

public theorem eq_bot_of_normal_isPGroup [Finite X] [IsSimpleGroup X] (hnc : ∃ a b : X, a * b ≠ b * a)
    (R : Subgroup X) (hR : R.Normal) (h2 : IsPGroup 2 R) : R = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hR.eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    rw [h] at h2
    have hX : IsPGroup 2 X := h2.of_equiv Subgroup.topEquiv
    obtain ⟨a, b, hab⟩ := hnc
    have : Nontrivial X := ⟨⟨a, b, fun h => hab (by rw [h])⟩⟩
    have hz : Nontrivial (Subgroup.center X) := hX.center_nontrivial
    rcases (inferInstance : (Subgroup.center X).Normal).eq_bot_or_eq_top with h3 | h3
    · obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : Subgroup.center X)
      rw [h3, Subgroup.mem_bot] at hx
      exact hx1 (Subtype.ext hx)
    · have : a ∈ Subgroup.center X := by rw [h3]; exact Subgroup.mem_top a
      exact hab ((Subgroup.mem_center_iff.mp this b).symm)

end CFSG.Quasithin.H13.F431.BN

namespace CFSG.Quasithin.H13.U3.P2
open Subgroup
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem relIndex_eq_two_pow {A B : Subgroup G} (hA : IsPGroup 2 A) :
    ∃ n, B.relIndex A = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := hA.exists_card_eq
  have hd : B.relIndex A ∣ 2 ^ m := hm ▸ Subgroup.relIndex_dvd_card B A
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨n, hn⟩

end CFSG.Quasithin.H13.U3.P2

namespace CFSG.ComponentClassification.Sol76.RankOneClass
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem exists_central_involution {T : Subgroup G} (hT : T ≠ ⊥) (hT2 : IsPGroup 2 T) :
    ∃ t ∈ T, orderOf t = 2 ∧ ∀ s ∈ T, s * t = t * s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT
  have hZ : Nontrivial (center T) := hT2.center_nontrivial
  obtain ⟨n, hn0, hn⟩ := ((hT2.to_subgroup (center T)).nontrivial_iff_card).mp hZ
  have h2 : 2 ∣ Nat.card (center T) := hn ▸ dvd_pow_self 2 hn0.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center T) 2 h2
  refine ⟨((z : T) : G), (z : T).2, ?_, fun s hs => ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz]
  · exact congrArg Subtype.val (mem_center_iff.mp z.2 ⟨s, hs⟩)

end CFSG.ComponentClassification.Sol76.RankOneClass

namespace CFSG.Goldschmidt75
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_two_pow_mem {H S : Subgroup G} [H.Normal] (hS : IsPGroup 2 S) (hG : H ⊔ S = ⊤)
    (g : G) : ∃ k : ℕ, g ^ (2 ^ k) ∈ H := by
  have hg : g ∈ ((S ⊔ H : Subgroup G) : Set G) := by
    rw [sup_comm, hG]
    exact Subgroup.mem_top g
  rw [mul_normal] at hg
  obtain ⟨s, hs, x, hx, rfl⟩ := hg
  obtain ⟨k, hk⟩ := hS ⟨s, hs⟩
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff x).mpr hx, mul_one, ← QuotientGroup.mk_pow]
  have : s ^ (2 ^ k) = 1 := congrArg Subtype.val hk
  rw [this, QuotientGroup.mk_one]

end CFSG.Goldschmidt75
