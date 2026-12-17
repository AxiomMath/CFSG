module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.Quasithin.H13.KGAutCover

open CFSG.ComponentClassification.OuterAutomorphisms

theorem index_inner_dvd_card_outer {X : Type*} [Group X] [Group.IsPerfect X]
    (A : Subgroup (MulAut X)) :
    ((MulAut.conj : X →* MulAut X).range.subgroupOf A).index ∣
      Nat.card (Outer (X ⧸ Subgroup.center X)) := by
  let f : ↥A →* Outer (X ⧸ Subgroup.center X) :=
    (centerQuotientOuterHom X).comp ((QuotientGroup.mk' (inner X)).comp A.subtype)
  have hker : f.ker = (MulAut.conj : X →* MulAut X).range.subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change centerQuotientOuterHom X (QuotientGroup.mk' (inner X) (a : MulAut X)) = 1 ↔
      (a : MulAut X) ∈ inner X
    rw [← QuotientGroup.eq_one_iff (N := inner X) (a : MulAut X)]
    constructor
    · intro h
      have h1 : centerQuotientOuterHom X (QuotientGroup.mk' (inner X) (a : MulAut X)) =
          centerQuotientOuterHom X 1 := by rw [map_one]; exact h
      exact centerQuotient_outer_injective X h1
    · intro h
      rw [QuotientGroup.mk'_apply, h, map_one]
  rw [← hker, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

noncomputable def innerEquiv (X : Type*) [Group X] :
    X ⧸ Subgroup.center X ≃* ↥(MulAut.conj : X →* MulAut X).range :=
  (QuotientGroup.quotientMulEquivOfEq (conj_ker_eq_center X)).symm.trans
    (QuotientGroup.quotientKerEquivRange _)

theorem exists_overgroup_of_odd_index {X : Type*} [Group X] [Finite X] [Group.IsPerfect X]
    (hout : Nat.card (Outer (X ⧸ Subgroup.center X)) ≤ 2) {A B : Subgroup (MulAut X)}
    (hA : (MulAut.conj : X →* MulAut X).range ≤ A) (hBA : B ≤ A)
    (hodd : ¬ 2 ∣ (B.subgroupOf A).index) {a : ℕ} (hB : Nat.card B = 2 ^ a * 27) :
    ∃ H S : Subgroup ↥(MulAut.conj : X →* MulAut X).range, IsPGroup 2 S ∧ ¬ 2 ∣ S.index ∧
      S ≤ H ∧ Nat.card H = 27 * Nat.card S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (MulAut X) :=
    Finite.of_injective (fun f : MulAut X => (f : X → X)) DFunLike.coe_injective
  have : Finite (MulAut (X ⧸ Subgroup.center X)) :=
    Finite.of_injective (fun f : MulAut (X ⧸ Subgroup.center X) =>
      (f : X ⧸ Subgroup.center X → X ⧸ Subgroup.center X)) DFunLike.coe_injective
  set I := (MulAut.conj : X →* MulAut X).range with hI
  have hk : I.relIndex A ≤ 2 :=
    (Nat.le_of_dvd Nat.card_pos (index_inner_dvd_card_outer A)).trans hout
  have hk0 : I.relIndex A ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hx : I.relIndex B ≤ I.relIndex A := Subgroup.relIndex_le_of_le_right hBA hk0
  have hx0 : I.relIndex B ≠ 0 := Subgroup.index_ne_zero_of_finite
  set J := I ⊓ B with hJ
  have h1 : J.relIndex B * B.relIndex A = J.relIndex A :=
    Subgroup.relIndex_mul_relIndex J B A inf_le_right hBA
  have h2 : J.relIndex I * I.relIndex A = J.relIndex A :=
    Subgroup.relIndex_mul_relIndex J I A inf_le_left hA
  have hJB : J.relIndex B = I.relIndex B := Subgroup.inf_relIndex_right I B
  have hcard : I.relIndex B * Nat.card J = Nat.card B := Subgroup.relIndex_mul_card I B
  have hy : ¬ 2 ∣ B.relIndex A := hodd
  rw [hJB] at h1
  have hJI : ¬ 2 ∣ J.relIndex I := by
    rcases (show I.relIndex A = 1 ∨ I.relIndex A = 2 by omega) with hA1 | hA2 <;>
      rcases (show I.relIndex B = 1 ∨ I.relIndex B = 2 by omega) with hB1 | hB2
    · rw [hB1] at h1; rw [hA1] at h2; omega
    · omega
    · rw [hB1] at h1; rw [hA2] at h2; omega
    · rw [hB2] at h1; rw [hA2] at h2; omega
  have hJc : ∃ c : ℕ, Nat.card J = 2 ^ c * 27 := by
    rcases (show I.relIndex B = 1 ∨ I.relIndex B = 2 by omega) with hB1 | hB2
    · refine ⟨a, ?_⟩
      rw [hB1, one_mul, hB] at hcard
      exact hcard
    · rw [hB2, hB] at hcard
      have ha : a ≠ 0 := by
        rintro rfl
        omega
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      refine ⟨b, ?_⟩
      rw [pow_succ] at hcard
      omega
  obtain ⟨c, hc⟩ := hJc
  set H := J.subgroupOf I with hH
  have hHcard : Nat.card H = Nat.card J :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : J ≤ I)).toEquiv
  have hHidx : H.index = J.relIndex I := rfl
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 ↥H))
  have hPi : ¬ 2 ∣ (P : Subgroup ↥H).index := P.not_dvd_index
  have hPc : Nat.card (P : Subgroup ↥H) = 2 ^ c :=
    card_eq_of_odd_index P.isPGroup hPi (hHcard.trans hc) (by decide)
  refine ⟨H, (P : Subgroup ↥H).map H.subtype, P.isPGroup.map _, ?_, Subgroup.map_subtype_le _, ?_⟩
  · rw [Subgroup.index_map_subtype, Nat.Prime.dvd_mul Nat.prime_two, hHidx]
    exact not_or.mpr ⟨hPi, hJI⟩
  · rw [Subgroup.card_map_of_injective H.subtype_injective, hPc, hHcard, hc, mul_comm]

end CFSG.Quasithin.H13.KGAutCover
