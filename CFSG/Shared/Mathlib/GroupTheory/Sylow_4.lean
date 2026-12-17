module

public import Mathlib.GroupTheory.Sylow

namespace CFSG.Monster.B
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_sylow_smul_iff {p : ℕ} {c y : G} {S : Sylow p G} :
    y ∈ ((c • S : Sylow p G) : Subgroup G) ↔ c⁻¹ * y * c ∈ (S : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def, MulAut.inv_def, mul_assoc]

end CFSG.Monster.B

namespace CFSG.HardMathSupport.Timmesfeld.Balance.Alt
open Subgroup
variable {M : Type*} [Group M]

public theorem card_comap_mk (O : Subgroup M) [O.Normal] (K : Subgroup (M ⧸ O)) :
    Nat.card (K.comap (QuotientGroup.mk' O)) = Nat.card O * Nat.card K :=
  QuotientGroup.card_preimage_mk O (K : Set (M ⧸ O))

end CFSG.HardMathSupport.Timmesfeld.Balance.Alt

namespace CFSG

public theorem exists_sylow_inf_normal {D : Type*} [Group D] [Finite D] {p : ℕ} [Fact p.Prime]
    (S : Sylow p D) (M : Subgroup D) [M.Normal] :
    ∃ Q : Sylow p M, (Q : Subgroup M).map M.subtype = (S : Subgroup D) ⊓ M := by
  set R : Subgroup D := (S : Subgroup D) ⊓ M with hR
  have hRp : IsPGroup p R := S.isPGroup.to_inf_left
  have h1 : R.relIndex (S : Subgroup D) * (S : Subgroup D).relIndex ((S : Subgroup D) ⊔ M) =
      R.relIndex ((S : Subgroup D) ⊔ M) :=
    Subgroup.relIndex_mul_relIndex (H := R) (K := (S : Subgroup D)) (L := (S : Subgroup D) ⊔ M)
      inf_le_left le_sup_left
  have h2 : R.relIndex M * M.relIndex ((S : Subgroup D) ⊔ M) =
      R.relIndex ((S : Subgroup D) ⊔ M) :=
    Subgroup.relIndex_mul_relIndex (H := R) (K := M) (L := (S : Subgroup D) ⊔ M)
      inf_le_right le_sup_right
  have h3 : M.relIndex ((S : Subgroup D) ⊔ M) = M.relIndex (S : Subgroup D) :=
    Subgroup.relIndex_sup_right (H := (S : Subgroup D)) (K := M)
  have h4 : R.relIndex (S : Subgroup D) = M.relIndex (S : Subgroup D) :=
    Subgroup.inf_relIndex_left (S : Subgroup D) M
  have ha : M.relIndex (S : Subgroup D) ≠ 0 :=
    Subgroup.index_ne_zero_of_finite (H := M.subgroupOf (S : Subgroup D))
  have h5 : R.relIndex M = (S : Subgroup D).relIndex ((S : Subgroup D) ⊔ M) := by
    have e : R.relIndex M * M.relIndex ((S : Subgroup D) ⊔ M) =
        M.relIndex (S : Subgroup D) * (S : Subgroup D).relIndex ((S : Subgroup D) ⊔ M) := by
      rw [h2, ← h1, h4]
    rw [h3] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha) (by rw [e, mul_comm])
  have hidx : ¬ p ∣ (R.subgroupOf M).index := by
    have : (R.subgroupOf M).index = R.relIndex M := rfl
    rw [this, h5]
    intro hd
    exact S.not_dvd_index (hd.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left))
  have hp : IsPGroup p (R.subgroupOf M) := hRp.comap_subtype
  refine ⟨hp.toSylow hidx, ?_⟩
  rw [IsPGroup.toSylow_coe, Subgroup.subgroupOf_map_subtype]
  exact inf_eq_left.2 inf_le_right

end CFSG

namespace CFSG.ABGLocalTools
open Subgroup
variable {G : Type*} [Group G]

public theorem relIndex_sup_eq_relIndex_of_normal [Finite G] (N P : Subgroup G) [N.Normal] :
    P.relIndex (N ⊔ P) = P.relIndex N := by
  have h1 := Subgroup.relIndex_mul_card P (N ⊔ P)
  have h2 := Subgroup.relIndex_mul_card N (N ⊔ P)
  have h3 := Subgroup.relIndex_mul_card N P
  have h4 := Subgroup.relIndex_mul_card P N
  have h5 : N.relIndex (N ⊔ P) = N.relIndex P := Subgroup.relIndex_sup_left P N
  rw [inf_eq_left.mpr (le_sup_right : P ≤ N ⊔ P)] at h1
  rw [inf_eq_left.mpr (le_sup_left : N ≤ N ⊔ P), h5] at h2
  rw [inf_comm] at h4
  have hpos : 0 < N.relIndex P * Nat.card (N ⊓ P : Subgroup G) := by
    rw [h3]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc P.relIndex (N ⊔ P) * (N.relIndex P * Nat.card (N ⊓ P : Subgroup G))
      = P.relIndex (N ⊔ P) * Nat.card P := by rw [h3]
    _ = N.relIndex P * Nat.card N := by rw [h1, h2]
    _ = P.relIndex N * (N.relIndex P * Nat.card (N ⊓ P : Subgroup G)) := by
        rw [← h4]
        ring

end CFSG.ABGLocalTools

namespace CFSG

public theorem _root_.IsPGroup.exists_mem_conj_mem_of_card_eq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {P Q R : Subgroup G}
    [Finite P] (hQP : Q ≤ P) (hQ : Nat.card Q = p ^ (Nat.card P).factorization p)
    (hRP : R ≤ P) (hR : IsPGroup p ↥R) : ∃ g ∈ P, ∀ r ∈ R, g⁻¹ * r * g ∈ Q := by
  let S0 : Sylow p P := Sylow.ofCard (Q.subgroupOf P)
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQP).toEquiv, hQ])
  have hpg : IsPGroup p ↥(R.subgroupOf P) := hR.of_equiv (Subgroup.subgroupOfEquivOfLe hRP).symm
  obtain ⟨S, hS⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P S0 S
  refine ⟨g, g.2, fun r hr => ?_⟩
  have hmem : (⟨r, hRP hr⟩ : P) ∈ ((g • S0 : Sylow p P) : Subgroup P) := by
    rw [hg]
    exact hS (Subgroup.mem_subgroupOf.2 hr)
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv] at hmem
  have : ((g⁻¹ * ⟨r, hRP hr⟩ * g : P) : G) ∈ Q := hmem
  simpa using this

end CFSG
