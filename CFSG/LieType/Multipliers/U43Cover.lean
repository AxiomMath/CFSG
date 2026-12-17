module

public import CFSG.LieType.Multipliers.KernelStructure
import Certificates.Kernel.Multipliers.U43Upper
public import CFSG.LieType.Multipliers.U43Kernel

public section

namespace CFSG.LieType.Multipliers.U43

open CFSG.CosetTable Subgroup

noncomputable def zkHom :
    Multiplicative (ZMod 3) × Multiplicative (ZMod 12) →* PG 2 coverWs :=
  MonoidHom.noncommCoprod (powHom (zk 5) 3 CertificateChecks.KernelU43.kernel_relations.1) (powHom (zk 6) 12 CertificateChecks.KernelU43.kernel_relations.2.1)
    fun a b => Commute.pow_pow
      (Commute.symm (Subgroup.mem_center_iff.mp (CertificateChecks.KernelU43.zk_central (k := 5) (by omega)) (zk 6))) _ _

theorem zk5_mem : zk 5 ∈ (zkHom).range :=
  ⟨(Multiplicative.ofAdd 1, 1), by
    simp only [zkHom, powHom, MonoidHom.noncommCoprod_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, toAdd_one, ZMod.val_zero, pow_zero, mul_one]
    exact pow_one (zk 5)⟩

theorem zk6_mem : zk 6 ∈ (zkHom).range :=
  ⟨(1, Multiplicative.ofAdd 1), by
    simp only [zkHom, powHom, MonoidHom.noncommCoprod_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
    exact pow_one (zk 6)⟩

theorem closure_zk_le {S : Set (PG 2 coverWs)}
    (hS : ∀ x ∈ S, ∃ k < 7, x = zk k) : closure S ≤ (zkHom).range := by
  rw [closure_le]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := hS x hx
  obtain ⟨h5, -, h0, h1, h2, h3, h4⟩ := CertificateChecks.KernelU43.kernel_relations
  have p6 : ∀ n : ℕ, zk 6 ^ n ∈ (zkHom).range := fun n => pow_mem zk6_mem n
  interval_cases k
  · rw [h0]; exact p6 6
  · rw [h1]; exact one_mem _
  · rw [h2]; exact one_mem _
  · rw [h3]; exact p6 6
  · rw [h4]; exact p6 3
  · exact zk5_mem
  · exact zk6_mem

theorem card_closure_zk {S : Set (PG 2 coverWs)}
    (hS : ∀ x ∈ S, ∃ k < 7, x = zk k) : Finite (closure S) ∧ Nat.card (closure S) ≤ 36 := by
  have hle := closure_zk_le hS
  have hfin : Finite (zkHom).range := Set.finite_range _ |>.to_subtype
  refine ⟨Finite.of_injective _ (Subgroup.inclusion_injective hle), ?_⟩
  calc Nat.card (closure S) ≤ Nat.card (zkHom).range := Subgroup.card_le_of_le hle
    _ ≤ Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 12)) :=
        Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    _ = 36 := by simp [Nat.card_eq_fintype_card]

end CFSG.LieType.Multipliers.U43
