module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
public import CFSG.ThirdParty.QiuzhenCFSG.Glauberman.Definitions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Data.ZMod.Basic
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.SpecificGroups.Dihedral
import CFSG.Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

namespace CFSG
end CFSG
open CFSG

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Odd-characteristic SL₂ is not involved in a dihedral-Sylow group

For an odd prime `p`, `SL₂(p)` contains an explicit quaternion subgroup.
That subgroup cannot lie in a cyclic or dihedral Sylow 2-subgroup.  Since the
cyclic-or-dihedral Sylow condition descends to subgroups and quotients, this
excludes `SL₂(p)` from every subquotient of a finite group with dihedral
Sylow 2-subgroups.
-/

open scoped MatrixGroups

namespace CFSG.GorensteinWalter

open Glauberman

public theorem exists_qd_parameters {p : ℕ} [Fact p.Prime] :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -1 := by
  rcases Nat.sq_add_sq_zmodEq p (-1) with ⟨a, b, _ha, _hb, hab⟩
  refine ⟨(a : ZMod p), (b : ZMod p), ?_⟩
  have hc := (ZMod.intCast_eq_intCast_iff
    ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) (-1) p).2 hab
  simpa using hc


private def qi {p : ℕ} [Fact p.Prime] : qdSL p :=
  ⟨!![(0 : ZMod p), -1; 1, 0], by
    simp [Matrix.det_fin_two_of]⟩

private def qj {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) : qdSL p :=
  ⟨!![a, b; b, -a], by
    rw [Matrix.det_fin_two_of]
    calc
      a * -a - b * b = -(a ^ 2 + b ^ 2) := by ring
      _ = 1 := by rw [hab]; simp⟩

set_option backward.isDefEq.respectTransparency false in
private lemma qi_sq {p : ℕ} [Fact p.Prime] :
    (qi (p := p)) ^ 2 = -(1 : qdSL p) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qi, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

set_option backward.isDefEq.respectTransparency false in
private lemma qj_sq {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    (qj a b hab) ^ 2 = -(1 : qdSL p) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qj, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simpa [pow_two, add_comm] using hab

set_option backward.isDefEq.respectTransparency false in
private lemma qi_mul_qj {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    qi * qj a b hab = -(qj a b hab * qi) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qi, qj, Matrix.mul_apply, Fin.sum_univ_two]

private lemma qi_inv {p : ℕ} [Fact p.Prime] :
    (qi (p := p))⁻¹ = -qi := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← pow_two, qi_sq]
  simp

private lemma qj_mul_qi {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    qj a b hab * qi = -(qi * qj a b hab) := by
  have h := congrArg Neg.neg (qi_mul_qj a b hab)
  simpa using h.symm

private lemma qj_conj_qi {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    qj a b hab * qi * (qj a b hab)⁻¹ = qi⁻¹ := by
  have hji : qj a b hab * qi = qi⁻¹ * qj a b hab := by
    rw [qj_mul_qi, qi_inv]
    simp
  rw [hji]
  group

private lemma qi_order {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2) :
    orderOf (qi (p := p)) = 4 := by
  change orderOf (qi (p := p)) = 2 ^ 2
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    apply neg_one_ne_one_qdSL hpodd
    rw [← qi_sq]
    exact h
  · calc
      qi ^ (2 ^ 2) = (qi ^ 2) ^ 2 := by rw [← pow_mul]; norm_num
      _ = (-(1 : qdSL p)) ^ 2 := by rw [qi_sq]
      _ = 1 := by simp

private def quaternionToQdSL {p : ℕ} [Fact p.Prime]
    (hpodd : p ≠ 2) (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    QuaternionGroup 2 →* qdSL p where
  toFun
    | QuaternionGroup.a i => qi ^ i.val
    | QuaternionGroup.xa i => qj a b hab * qi ^ i.val
  map_one' := by
    change qi ^ 0 = 1
    simp
  map_mul' := by
    have hn : orderOf (qi (p := p)) = 4 := qi_order hpodd
    have hrel : qj a b hab * qi * (qj a b hab)⁻¹ = qi⁻¹ :=
      qj_conj_qi a b hab
    rintro (i | i) (j | j)
    · change qi ^ (i + j).val = qi ^ i.val * qi ^ j.val
      exact pow_val_add_eq' hn i j
    · change qj a b hab * qi ^ (j - i).val =
        qi ^ i.val * (qj a b hab * qi ^ j.val)
      symm
      calc
        qi ^ i.val * (qj a b hab * qi ^ j.val) =
            (qi ^ i.val * qj a b hab) * qi ^ j.val := by rw [mul_assoc]
        _ = (qj a b hab * qi ^ (-(i.val : ℤ))) * qi ^ j.val := by
          rw [pow_mul_rel' hrel i.val]
        _ = qj a b hab *
            (qi ^ (-(i.val : ℤ)) * qi ^ (j.val : ℤ)) := by
          rw [mul_assoc, zpow_natCast]
        _ = qj a b hab * qi ^ ((j.val : ℤ) - (i.val : ℤ)) := by
          rw [← zpow_add]
          congr 2
          ring
        _ = qj a b hab * qi ^ (j - i).val := by rw [pow_val_sub_zpow' hn i j]
    · change qj a b hab * qi ^ (i + j).val =
        (qj a b hab * qi ^ i.val) * qi ^ j.val
      rw [pow_val_add_eq' hn]
      simp [mul_assoc]
    · change qi ^ (((2 : ZMod 4) + j - i).val) =
        (qj a b hab * qi ^ i.val) * (qj a b hab * qi ^ j.val)
      symm
      calc
        (qj a b hab * qi ^ i.val) * (qj a b hab * qi ^ j.val) =
            qj a b hab * (qi ^ i.val * qj a b hab) * qi ^ j.val := by group
        _ = qj a b hab * (qj a b hab * qi ^ (-(i.val : ℤ))) *
            qi ^ j.val := by rw [pow_mul_rel' hrel i.val]
        _ = (qj a b hab) ^ 2 *
            (qi ^ (-(i.val : ℤ)) * qi ^ (j.val : ℤ)) := by
          rw [pow_two]
          group
        _ = qi ^ 2 *
            (qi ^ (-(i.val : ℤ)) * qi ^ (j.val : ℤ)) := by
          rw [qj_sq, qi_sq]
        _ = qi ^ 2 * qi ^ ((j.val : ℤ) - (i.val : ℤ)) := by
          rw [← zpow_add]
          congr 2
          ring
        _ = qi ^ 2 * qi ^ (j - i).val := by rw [pow_val_sub_zpow' hn i j]
        _ = qi ^ ((2 : ZMod 4) + (j - i)).val := by
          simpa only [show (2 : ZMod 4).val = 2 by decide] using
            (pow_val_add_eq' hn (2 : ZMod 4) (j - i)).symm
        _ = qi ^ ((2 : ZMod 4) + j - i).val := by
          congr 2
          ring

private lemma qj_not_mem_zpowers_qi {p : ℕ} [Fact p.Prime]
    (hpodd : p ≠ 2) (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    qj a b hab ∉ Subgroup.zpowers (qi (p := p)) := by
  intro hj
  rcases (Subgroup.mem_zpowers_iff.mp hj) with ⟨k, hk⟩
  have hcomm : qj a b hab * qi = qi * qj a b hab := by
    rw [← hk]
    exact ((Commute.refl (qi (p := p))).zpow_left k).eq
  have hneg : qi * qj a b hab = -(qi * qj a b hab) := by
    calc
      qi * qj a b hab = qj a b hab * qi := hcomm.symm
      _ = -(qi * qj a b hab) := qj_mul_qi a b hab
  have hone : (1 : qdSL p) = -1 := by
    calc
      (1 : qdSL p) = (qi * qj a b hab)⁻¹ * (qi * qj a b hab) := by simp
      _ = (qi * qj a b hab)⁻¹ * (-(qi * qj a b hab)) :=
        congrArg (fun y : qdSL p => (qi * qj a b hab)⁻¹ * y) hneg
      _ = -1 := by rw [mul_neg]; simp
  exact neg_one_ne_one_qdSL hpodd hone.symm

private lemma quaternionToQdSL_injective {p : ℕ} [Fact p.Prime]
    (hpodd : p ≠ 2) (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1) :
    Function.Injective (quaternionToQdSL hpodd a b hab) := by
  have hn : orderOf (qi (p := p)) = 4 := qi_order hpodd
  have hpows {i j : ZMod 4}
      (h : (qi (p := p)) ^ i.val = qi ^ j.val) : i = j := by
    apply ZMod.val_injective
    exact pow_injOn_Iio_orderOf (x := qi (p := p))
      (by simpa [hn] using i.val_lt)
      (by simpa [hn] using j.val_lt) h
  rintro (i | i) (j | j) h
  · change qi ^ i.val = qi ^ j.val at h
    congr 1
    exact hpows h
  · exfalso
    change qi ^ i.val = qj a b hab * qi ^ j.val at h
    apply qj_not_mem_zpowers_qi hpodd a b hab
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(i.val : ℤ) - (j.val : ℤ), ?_⟩
    calc
      qi ^ ((i.val : ℤ) - (j.val : ℤ)) =
          qi ^ (i.val : ℤ) * qi ^ (-(j.val : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add]
      _ = qi ^ i.val * (qi ^ j.val)⁻¹ := by
        rw [zpow_natCast, zpow_neg, zpow_natCast]
      _ = (qj a b hab * qi ^ j.val) * (qi ^ j.val)⁻¹ := by rw [h]
      _ = qj a b hab := by group
  · exfalso
    change qj a b hab * qi ^ i.val = qi ^ j.val at h
    apply qj_not_mem_zpowers_qi hpodd a b hab
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(j.val : ℤ) - (i.val : ℤ), ?_⟩
    calc
      qi ^ ((j.val : ℤ) - (i.val : ℤ)) =
          qi ^ (j.val : ℤ) * qi ^ (-(i.val : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add]
      _ = qi ^ j.val * (qi ^ i.val)⁻¹ := by
        rw [zpow_natCast, zpow_neg, zpow_natCast]
      _ = (qj a b hab * qi ^ i.val) * (qi ^ i.val)⁻¹ := by rw [h]
      _ = qj a b hab := by group
  · change qj a b hab * qi ^ i.val = qj a b hab * qi ^ j.val at h
    congr 1
    apply hpows
    exact mul_left_cancel h

private lemma quaternionGroupTwo_eq_a_two_of_involution
    {x : QuaternionGroup 2} (hx : GorensteinWalter.IsInvolution x) :
    x = QuaternionGroup.a (2 : ZMod 4) := by
  cases x with
  | xa i =>
      have horder : orderOf (QuaternionGroup.xa i : QuaternionGroup 2) = 2 :=
        orderOf_eq_prime hx.2 hx.1
      rw [QuaternionGroup.orderOf_xa] at horder
      norm_num at horder
  | a i =>
      have horder : orderOf (QuaternionGroup.a i : QuaternionGroup 2) = 2 :=
        orderOf_eq_prime hx.2 hx.1
      rw [QuaternionGroup.orderOf_a] at horder
      have hdiv_mul := Nat.div_mul_cancel (Nat.gcd_dvd_left 4 i.val)
      rw [horder] at hdiv_mul
      have hgcd : Nat.gcd 4 i.val = 2 := by omega
      have htwo_dvd : 2 ∣ i.val := by
        obtain ⟨c, hc⟩ := Nat.gcd_dvd_right 4 i.val
        exact ⟨c, by simpa [hgcd] using hc⟩
      obtain ⟨c, hc⟩ := htwo_dvd
      have hilt : i.val < 4 := ZMod.val_lt i
      have hine : i.val ≠ 0 := by
        intro hi0
        apply hx.1
        rw [QuaternionGroup.one_def]
        congr 1
        exact (ZMod.val_eq_zero i).mp hi0
      have hc1 : c = 1 := by omega
      congr 1
      apply ZMod.val_injective
      rw [hc, hc1]
      exact (ZMod.val_natCast_of_lt (n := 4) (a := 2) (by norm_num)).symm

private lemma quaternionGroupTwo_involution_unique
    (x y : QuaternionGroup 2) (hx : GorensteinWalter.IsInvolution x)
    (hy : GorensteinWalter.IsInvolution y) : x = y :=
  (quaternionGroupTwo_eq_a_two_of_involution hx).trans
    (quaternionGroupTwo_eq_a_two_of_involution hy).symm

private lemma quaternionGroupTwo_not_dihedral {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nonempty (QuaternionGroup 2 ≃* DihedralGroup (2 ^ k)) := by
  rintro ⟨e⟩
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  let s0 : DihedralGroup (2 ^ k) := DihedralGroup.sr 0
  let s1 : DihedralGroup (2 ^ k) := DihedralGroup.sr 1
  have hs0 : GorensteinWalter.IsInvolution s0 := by
    constructor
    · intro h
      change DihedralGroup.sr 0 = 1 at h
      rw [DihedralGroup.one_def] at h
      injection h
    · rw [pow_two]
      exact DihedralGroup.sr_mul_self 0
  have hs1 : GorensteinWalter.IsInvolution s1 := by
    constructor
    · intro h
      change DihedralGroup.sr 1 = 1 at h
      rw [DihedralGroup.one_def] at h
      injection h
    · rw [pow_two]
      exact DihedralGroup.sr_mul_self 1
  have hpre0 : GorensteinWalter.IsInvolution (e.symm s0) := by
    constructor
    · intro h
      apply hs0.1
      have := congrArg e h
      simpa using this
    · simpa using congrArg e.symm hs0.2
  have hpre1 : GorensteinWalter.IsInvolution (e.symm s1) := by
    constructor
    · intro h
      apply hs1.1
      have := congrArg e h
      simpa using this
    · simpa using congrArg e.symm hs1.2
  have heq : e.symm s0 = e.symm s1 :=
    quaternionGroupTwo_involution_unique _ _ hpre0 hpre1
  have hs01 : s0 = s1 := e.symm.injective heq
  have h01 : (0 : ZMod (2 ^ k)) = 1 := DihedralGroup.sr.inj hs01
  have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by omega)
  have : Fact (1 < 2 ^ k) := ⟨hpow⟩
  have hval := congrArg ZMod.val h01
  norm_num [ZMod.val_zero, ZMod.val_one] at hval

private theorem qdSL_not_hasCyclicOrDihedralSylowTwo
    {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2) :
    ¬ GorensteinWalter.HasCyclicOrDihedralSylowTwo (qdSL p) := by
  intro hSylow
  obtain ⟨a, b, hab⟩ := exists_qd_parameters (p := p)
  let φ : QuaternionGroup 2 →* qdSL p := quaternionToQdSL hpodd a b hab
  have hφinj : Function.Injective φ := by
    simpa [φ] using quaternionToQdSL_injective hpodd a b hab
  have hR : IsPGroup 2 φ.range :=
    q8_isPGroup.of_surjective φ.rangeRestrict
      φ.rangeRestrict_surjective
  obtain ⟨S, hRS⟩ := hR.exists_le_sylow
  have eφ : QuaternionGroup 2 ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ hxy ↦ hφinj (congrArg Subtype.val hxy), φ.rangeRestrict_surjective⟩
  rcases hSylow S with hScyc | ⟨m, hm, ⟨eS⟩⟩
  · have : IsCyclic S := hScyc
    have hRcyc : IsCyclic φ.range := Subgroup.isCyclic_of_le hRS
    exact quaternionGroupTwo_not_isCyclic ((eφ.isCyclic).mpr hRcyc)
  · let Rsub : Subgroup S := φ.range.subgroupOf (S : Subgroup (qdSL p))
    let T : Subgroup (DihedralGroup (2 ^ m)) := Rsub.map eS.toMonoidHom
    have eRS : φ.range ≃* Rsub := by
      simpa [Rsub] using (Subgroup.subgroupOfEquivOfLe hRS).symm
    have eRT : Rsub ≃* T := by
      simpa [T] using
        (Subgroup.equivMapOfInjective Rsub eS.toMonoidHom eS.injective)
    let eQT : QuaternionGroup 2 ≃* T := eφ.trans (eRS.trans eRT)
    rcases isCyclic_or_dihedral_of_subgroup_dihedral_two_group hm T with
      hTcyc | ⟨k, hk, ⟨eTk⟩⟩
    · exact quaternionGroupTwo_not_isCyclic ((eQT.isCyclic).mpr hTcyc)
    · exact quaternionGroupTwo_not_dihedral hk ⟨eQT.trans eTk⟩

private theorem hasCyclicOrDihedralSylowTwo_subgroup
    {G : Type*} [Group G] [Finite G]
    (hG : GorensteinWalter.HasDihedralSylowTwo G) (K : Subgroup G) :
    GorensteinWalter.HasCyclicOrDihedralSylowTwo K := by
  intro S
  rcases Sylow.exists_comap_subtype_eq S with ⟨Q, hQ⟩
  rcases hG Q with ⟨m, hm, ⟨eQ⟩⟩
  have hSleQ : (S : Subgroup K).map K.subtype ≤ (Q : Subgroup G) := by
    rw [← hQ]
    exact Subgroup.map_comap_le K.subtype Q
  let S' : Subgroup G := (S : Subgroup K).map K.subtype
  let S'' : Subgroup (DihedralGroup (2 ^ m)) :=
    (S'.subgroupOf (Q : Subgroup G)).map eQ.toMonoidHom
  have eSS' : S ≃* S' := by
    simpa [S'] using
      (Subgroup.equivMapOfInjective (S : Subgroup K) K.subtype
        Subtype.coe_injective)
  have eS'Q : S' ≃* S'.subgroupOf (Q : Subgroup G) :=
    (Subgroup.subgroupOfEquivOfLe hSleQ).symm
  have eQS'' : S'.subgroupOf (Q : Subgroup G) ≃* S'' := by
    simpa [S''] using
      (Subgroup.equivMapOfInjective (S'.subgroupOf (Q : Subgroup G))
        eQ.toMonoidHom eQ.injective)
  let e : S ≃* S'' := eSS'.trans (eS'Q.trans eQS'')
  rcases isCyclic_or_dihedral_of_subgroup_dihedral_two_group hm S'' with
    hcyc | ⟨k, hk, ⟨ek⟩⟩
  · exact Or.inl ((e.isCyclic).mpr hcyc)
  · exact Or.inr ⟨k, hk, ⟨e.trans ek⟩⟩


private theorem cyclic_or_dihedral_of_surjective_dihedral_twoGroup
    {H : Type*} [Group H] [Finite H] {m : ℕ} (_hm : 1 ≤ m)
    (f : DihedralGroup (2 ^ m) →* H) (hf : Function.Surjective f)
    (hH : IsPGroup 2 H) :
    IsCyclic H ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (H ≃* DihedralGroup (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ρ : H := f (DihedralGroup.r 1)
  let σ : H := f (DihedralGroup.sr 1)
  have hσ2 : σ ^ 2 = 1 := by
    have hs : (DihedralGroup.sr 1 : DihedralGroup (2 ^ m)) ^ 2 = 1 := by
      rw [pow_two]
      exact DihedralGroup.sr_mul_self 1
    simpa [σ, map_pow] using congrArg f hs
  have hrelD :
      (DihedralGroup.sr 1 : DihedralGroup (2 ^ m)) * DihedralGroup.r 1 *
          (DihedralGroup.sr 1)⁻¹ = (DihedralGroup.r 1)⁻¹ := by
    calc
      (DihedralGroup.sr 1 : DihedralGroup (2 ^ m)) * DihedralGroup.r 1 *
          (DihedralGroup.sr 1)⁻¹ =
          DihedralGroup.sr (1 + 1) * (DihedralGroup.sr 1)⁻¹ := by
            rw [DihedralGroup.sr_mul_r]
      _ = DihedralGroup.sr (1 + 1) * DihedralGroup.sr 1 := by
            rw [DihedralGroup.inv_sr]
      _ = DihedralGroup.r (1 - (1 + 1)) := by
            rw [DihedralGroup.sr_mul_sr]
      _ = DihedralGroup.r (-1) := by congr 1; abel
      _ = (DihedralGroup.r 1)⁻¹ := by rw [DihedralGroup.inv_r]
  have hrel : σ * ρ * σ⁻¹ = ρ⁻¹ := by
    calc
      σ * ρ * σ⁻¹ =
          f ((DihedralGroup.sr 1 : DihedralGroup (2 ^ m)) *
              DihedralGroup.r 1) * f ((DihedralGroup.sr 1)⁻¹) := by
            rw [map_mul, map_inv]
      _ = f ((DihedralGroup.sr 1 : DihedralGroup (2 ^ m)) *
            DihedralGroup.r 1 * (DihedralGroup.sr 1)⁻¹) :=
        (map_mul f _ _).symm
      _ = f ((DihedralGroup.r 1 : DihedralGroup (2 ^ m))⁻¹) :=
        congrArg f hrelD
      _ = (f (DihedralGroup.r 1))⁻¹ := map_inv f _
      _ = ρ⁻¹ := rfl
  have hgen : ⊤ = Subgroup.zpowers ρ ⊔ Subgroup.zpowers σ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := hf x
      have hy : y ∈
          Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m)) ⊔
            Subgroup.zpowers (DihedralGroup.sr 1 : DihedralGroup (2 ^ m)) := by
        rw [dihedral_two_group_generated]
        trivial
      have hfy : f y ∈
          (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m)) ⊔
            Subgroup.zpowers (DihedralGroup.sr 1 : DihedralGroup (2 ^ m))).map f :=
        (Subgroup.mem_map).mpr ⟨y, hy, rfl⟩
      simpa [ρ, σ, Subgroup.map_sup, MonoidHom.map_zpowers] using hfy
    · exact le_top
  rcases GorensteinWalter.isCyclic_or_dihedral_of_generators ρ σ hgen hσ2 hrel with
    hcyc | hdih
  · exact Or.inl hcyc
  · obtain ⟨k, hkorder⟩ := (IsPGroup.iff_orderOf.mp hH) ρ
    by_cases hk0 : k = 0
    · left
      have hcyc1 : IsCyclic (DihedralGroup 1) :=
        isCyclic_of_prime_card (p := 2) (by rw [DihedralGroup.nat_card])
      have e1 : Nonempty (H ≃* DihedralGroup 1) := by
        rw [hkorder, hk0, pow_zero] at hdih
        exact hdih
      exact (e1.some.isCyclic).mpr hcyc1
    · right
      refine ⟨k, Nat.one_le_iff_ne_zero.mpr hk0, ?_⟩
      rw [hkorder] at hdih
      exact hdih

private theorem hasCyclicOrDihedralSylowTwo_mapSurjective
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : GorensteinWalter.HasCyclicOrDihedralSylowTwo G)
    (f : G →* H) (hf : Function.Surjective f) :
    GorensteinWalter.HasCyclicOrDihedralSylowTwo H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro S
  rcases Sylow.mapSurjective_surjective (p := 2) (f := f) hf S with ⟨Q, hQ⟩
  have hSm : (Q : Subgroup G).map f = (S : Subgroup H) := by
    rw [← Sylow.coe_mapSurjective hf Q]
    exact congrArg (fun X : Sylow 2 H ↦ (X : Subgroup H)) hQ
  let eMapS : ((Q : Subgroup G).map f) ≃* S :=
    MulEquiv.subgroupCongr hSm
  let g : Q →* S :=
    eMapS.toMonoidHom.comp (f.subgroupMap (Q : Subgroup G))
  have hg : Function.Surjective g :=
    eMapS.surjective.comp (MonoidHom.subgroupMap_surjective f (Q : Subgroup G))
  rcases hG Q with hQcyc | ⟨m, hm, ⟨eQ⟩⟩
  · have : IsCyclic Q := hQcyc
    exact Or.inl (isCyclic_of_surjective g hg)
  · let gD : DihedralGroup (2 ^ m) →* S :=
      g.comp eQ.symm.toMonoidHom
    have hgD : Function.Surjective gD := hg.comp eQ.symm.surjective
    exact cyclic_or_dihedral_of_surjective_dihedral_twoGroup hm gD hgD S.isPGroup

public theorem qdSL_not_involved_of_hasDihedralSylowTwo
    {G : Type*} [Group G] [Finite G]
    (hG : GorensteinWalter.HasDihedralSylowTwo G)
    {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2) :
    ¬ Glauberman.Involved (qdSL p) G := by
  rintro ⟨K, N, hN, ⟨e⟩⟩
  let : N.Normal := hN
  have hK : GorensteinWalter.HasCyclicOrDihedralSylowTwo K :=
    hasCyclicOrDihedralSylowTwo_subgroup hG K
  have hKN := hasCyclicOrDihedralSylowTwo_mapSurjective hK
    (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hSL : GorensteinWalter.HasCyclicOrDihedralSylowTwo (qdSL p) :=
    GorensteinWalter.hasCyclicOrDihedralSylowTwo_of_mulEquiv e.symm hKN
  exact qdSL_not_hasCyclicOrDihedralSylowTwo hpodd hSL


end CFSG.GorensteinWalter

namespace CFSG.GorensteinWalter
universe u
open CFSG
open scoped Pointwise
open scoped commutatorElement
open scoped IsMulCommutative

/-- Lift a centralizer element from `E/Z(E)` to an element of `E` fixed by
the normalizing involution `s`: if `[s,x] ∈ Z(E)`, then `s` fixes some
`z*x` with `z ∈ Z(E)`. -/
public lemma centralizer_lift_of_odd_center
    {G : Type u} [Group G] [Finite G]
    (E : Subgroup G) (s : G)
    (hsE : Subgroup.zpowers s ≤ Subgroup.normalizer (E : Set G))
    (hs2 : s * s = 1)
    (hZodd : Odd (Nat.card ((Subgroup.center E).map E.subtype)))
    {x : E}
    (hxfix : s * (x : G) * s⁻¹ * (x : G)⁻¹ ∈
      (Subgroup.center E).map E.subtype) :
    ∃ z : (Subgroup.center E).map E.subtype,
      s * ((z : G) * (x : G)) * s⁻¹ = (z : G) * (x : G) := by
  classical
  by_cases hs1 : s = 1
  · refine ⟨1, ?_⟩
    simp [hs1]
  let A : Subgroup G := Subgroup.zpowers s
  let Z : Subgroup G := (Subgroup.center E).map E.subtype
  have hmap (a : G) (ha : a ∈ A) : ∀ y : G, y ∈ Z → a * y * a⁻¹ ∈ Z := by
    intro y hy
    rcases Subgroup.mem_map.mp hy with ⟨c, hc, rfl⟩
    have haE : a ∈ Subgroup.normalizer (E : Set G) := hsE ha
    have hconj_mem : a * (c : G) * a⁻¹ ∈ E :=
      ((Subgroup.mem_normalizer_iff.mp haE) (c : G)).mp (c : E).2
    have hconj_center : (⟨a * (c : G) * a⁻¹, hconj_mem⟩ : E) ∈
        Subgroup.center E := by
      rw [Subgroup.mem_center_iff]
      intro e
      have hainv : a⁻¹ ∈ Subgroup.normalizer (E : Set G) :=
        (Subgroup.normalizer (E : Set G)).inv_mem haE
      have hback : a⁻¹ * (e : G) * a ∈ E :=
        by
          have h := ((Subgroup.mem_normalizer_iff.mp hainv) (e : G)).mp e.property
          simpa using h
      have hc_comm : (c : G) * (a⁻¹ * (e : G) * a) =
          (a⁻¹ * (e : G) * a) * (c : G) := by
        have h := Subgroup.mem_center_iff.mp hc
          (⟨a⁻¹ * (e : G) * a, hback⟩ : E)
        exact (congrArg Subtype.val h).symm
      apply Subtype.ext
      change (e : G) * (a * (c : G) * a⁻¹) =
        (a * (c : G) * a⁻¹) * (e : G)
      calc
        (e : G) * (a * (c : G) * a⁻¹) =
            a * ((a⁻¹ * (e : G) * a) * (c : G)) * a⁻¹ := by group
        _ = a * ((c : G) * (a⁻¹ * (e : G) * a)) * a⁻¹ := by
          rw [← hc_comm]
        _ = (a * (c : G) * a⁻¹) * (e : G) := by group
    exact Subgroup.mem_map.mpr
      ⟨⟨a * (c : G) * a⁻¹, hconj_mem⟩, hconj_center, rfl⟩
  have hAZ : A ≤ Subgroup.normalizer (Z : Set G) := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      exact hmap a ha y hy
    · intro hy
      have hainvA : a⁻¹ ∈ A := A.inv_mem ha
      have hback := hmap a⁻¹ hainvA (a * y * a⁻¹) hy
      change a⁻¹ * (a * y * a⁻¹) * (a⁻¹)⁻¹ ∈ Z at hback
      simpa [mul_assoc] using hback
  let : MulDistribMulAction A Z :=
    Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ
  let : MulDistribMulAction (↥A) (↥Z) :=
    Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ
  let : CommGroup Z := by
    dsimp [Z]
    infer_instance
  have hAcard : Nat.card A = 2 := by
    dsimp [A]
    have hord : orderOf s = 2 :=
      orderOf_eq_prime (by simpa [pow_two] using hs2) hs1
    rw [Nat.card_zpowers, hord]
  have hcop : Nat.Coprime (Nat.card A) (Nat.card Z) := by
    rw [hAcard]
    exact hZodd.coprime_two_right.symm
  have hdefect (a : A) : (x : G)⁻¹ * (a : G) * (x : G) * (a : G)⁻¹ ∈ Z := by
    rcases Subgroup.mem_zpowers_iff.mp a.2 with ⟨k, hk⟩
    rcases ComponentClassification.HarrisLit.Hin.zpow_eq_one_or_eq hs2 k with h1 | hs
    · have ha : (a : G) = 1 := by
        simpa [hk] using h1
      rw [ha]
      simp
    · have ha : (a : G) = s := by
        simpa [hk] using hs
      rw [ha]
      have hrewrite : (x : G)⁻¹ * s * (x : G) * s⁻¹ =
          (x : G)⁻¹ * (s * (x : G) * s⁻¹ * (x : G)⁻¹) * (x : G) := by group
      rw [hrewrite]
      obtain ⟨d0, hd0, hd0val⟩ := hxfix
      have hd0center : (d0 : E) ∈ Subgroup.center E := hd0
      have hfix : (x : G)⁻¹ * (d0 : G) * x = (d0 : G) := by
        have h := Subgroup.mem_center_iff.mp hd0center x
        have hd : (d0 : G) * (x : G) = (x : G) * (d0 : G) :=
          by simpa using (congrArg Subtype.val h).symm
        calc
          (x : G)⁻¹ * (d0 : G) * x = (x : G)⁻¹ * ((d0 : G) * (x : G)) := by group
          _ = (x : G)⁻¹ * ((x : G) * (d0 : G)) := by rw [hd]
          _ = d0 := by group
      rw [← hd0val]
      rw [Subgroup.mem_map]
      refine ⟨d0, hd0, ?_⟩
      simp [hfix]
  let c : A → Z := fun a =>
    ⟨(x : G)⁻¹ * (a : G) * (x : G) * (a : G)⁻¹, hdefect a⟩
  have hcocycle : @IsCocycle₁ (↥A) (↥Z) _ _
      (Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ) c := by
    intro a b
    apply Subtype.ext
    let : MulDistribMulAction (↥A) (↥Z) :=
      Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ
    change (x : G)⁻¹ * (a * b : G) * (x : G) * (a * b : G)⁻¹ =
      ((x : G)⁻¹ * (a : G) * (x : G) * (a : G)⁻¹) *
        (a * ((x : G)⁻¹ * (b : G) * (x : G) * (b : G)⁻¹) * a⁻¹)
    simp only [Subgroup.coe_inv]
    group
  obtain ⟨z, hz⟩ :=
    @exists_coboundary_of_cocycle_of_coprime_card (↥A) (↥Z) _ _ _ _
      (Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ) c hcocycle hcop
  let sA : A := ⟨s, Subgroup.mem_zpowers s⟩
  let a : G := (x : G)⁻¹ * s * (x : G) * s⁻¹
  have hcs : a = ((sA • z : Z) : G)⁻¹ * (z : G) := by
    let : MulDistribMulAction (↥A) (↥Z) :=
      Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ
    have h := congrArg Subtype.val (hz sA)
    change (x : G)⁻¹ * s * (x : G) * s⁻¹ = ((sA • z : Z) : G)⁻¹ * (z : G) at h
    simpa [a, c, sA] using h
  have hzsmul : ((sA • z : Z) : G) = s * (z : G) * s⁻¹ := by
    let : MulDistribMulAction (↥A) (↥Z) :=
      Subgroup.conjMulDistribMulActionOfLeNormalizer A Z hAZ
    change s * (z : G) * s⁻¹ = s * (z : G) * s⁻¹
    rfl
  obtain ⟨d0, hd0, hd0val⟩ := hxfix
  have hd0center : (d0 : E) ∈ Subgroup.center E := hd0
  have hfix : (x : G)⁻¹ * (d0 : G) * x = (d0 : G) := by
    have h := Subgroup.mem_center_iff.mp hd0center x
    have hd : (d0 : G) * (x : G) = (x : G) * (d0 : G) :=
      by simpa using (congrArg Subtype.val h).symm
    calc
      (x : G)⁻¹ * (d0 : G) * x = (x : G)⁻¹ * ((d0 : G) * (x : G)) := by group
      _ = (x : G)⁻¹ * ((x : G) * (d0 : G)) := by rw [hd]
      _ = d0 := by group
  have ha_eq : a = (d0 : G) := by
    dsimp [a]
    calc
      (x : G)⁻¹ * s * (x : G) * s⁻¹ =
          (x : G)⁻¹ * (s * (x : G) * s⁻¹) := by group
      _ = (x : G)⁻¹ * ((d0 : G) * (x : G)) := by
        congr 1
        calc
          s * (x : G) * s⁻¹ = s * (x : G) * s⁻¹ * (x : G)⁻¹ * (x : G) := by group
          _ = (d0 : G) * (x : G) := by
            exact congrArg (fun y : G => y * (x : G)) hd0val.symm
      _ = (d0 : G) := by
        calc
          (x : G)⁻¹ * ((d0 : G) * (x : G)) =
              (x : G)⁻¹ * (d0 : G) * (x : G) := by group
          _ = (d0 : G) := hfix
  have hzs : s * (z : G) * s⁻¹ = (z : G) * a⁻¹ := by
    have h1 : (s * (z : G) * s⁻¹) * a = (z : G) := by
      rw [hcs, hzsmul]
      group
    calc
      s * (z : G) * s⁻¹ = (s * (z : G) * s⁻¹) * 1 := by simp
      _ = (s * (z : G) * s⁻¹) * (a * a⁻¹) := by group
      _ = ((s * (z : G) * s⁻¹) * a) * a⁻¹ := by group
      _ = (z : G) * a⁻¹ := by rw [h1]
  have hxs : s * (x : G) * s⁻¹ = a * (x : G) := by
    calc
      s * (x : G) * s⁻¹ = s * (x : G) * s⁻¹ * (x : G)⁻¹ * (x : G) := by group
      _ = (d0 : G) * (x : G) := by
        exact congrArg (fun y : G => y * (x : G)) hd0val.symm
      _ = a * (x : G) := by
        exact congrArg (fun y : G => y * (x : G)) ha_eq.symm
  refine ⟨z, ?_⟩
  calc
    s * ((z : G) * (x : G)) * s⁻¹ =
        (s * (z : G) * s⁻¹) * (s * (x : G) * s⁻¹) := by group
    _ = ((z : G) * a⁻¹) * (a * (x : G)) := by rw [hzs, hxs]
    _ = (z : G) * (x : G) := by group

end CFSG.GorensteinWalter
