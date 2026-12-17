module


public import Mathlib.GroupTheory.PGroup

public section

open Subgroup

namespace CFSG.GroupTheory.CoprimeActionSupport.NormalPSubgroupMeetsCenter

theorem inf_center_ne_bot {E : Type*} [Group E] [Finite E] {p : ℕ} [Fact p.Prime]
    (hE : IsPGroup p E) (N : Subgroup E) [N.Normal] (hN : N ≠ ⊥) :
    N ⊓ Subgroup.center E ≠ ⊥ := by
  classical
  let : MulAction E N := MulAction.compHom N (MulAut.conjNormal : E →* MulAut N)
  have hsm : ∀ (g : E) (n : N), ((g • n : N) : E) = g * n * g⁻¹ := fun g n => rfl
  have hNp : IsPGroup p N := hE.to_subgroup N
  have hdvd : p ∣ Nat.card N := by
    have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
    obtain ⟨n, hn0, hn⟩ := hNp.nontrivial_iff_card.mp inferInstance
    exact hn.symm ▸ dvd_pow_self _ (ne_of_gt hn0)
  have h1 : (1 : N) ∈ MulAction.fixedPoints E N := fun g => by
    apply Subtype.ext; simp [hsm]
  obtain ⟨a, ha, hne⟩ := hE.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd h1
  intro hbot
  apply hne
  have hmem : (a : E) ∈ N ⊓ Subgroup.center E := by
    refine ⟨a.2, ?_⟩
    show (a:E) ∈ Subgroup.center E
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg Subtype.val (ha g)
    rw [hsm] at this
    calc g * a = g * a * g⁻¹ * g := by group
      _ = a * g := by rw [this]
  rw [hbot] at hmem
  exact (Subtype.ext (by simpa using hmem)).symm

theorem eq_bot_of_inf_center_eq_bot {E : Type*} [Group E] [Finite E] {p : ℕ} [Fact p.Prime]
    (hE : IsPGroup p E) (N : Subgroup E) [N.Normal]
    (h : N ⊓ Subgroup.center E = ⊥) : N = ⊥ := by
  by_contra hN
  exact inf_center_ne_bot hE N hN h

end CFSG.GroupTheory.CoprimeActionSupport.NormalPSubgroupMeetsCenter

end

namespace CFSG.ComponentClassification.GrSLit.L34Sec5S

public theorem exists_involution_mem_of_normal_two
    {H : Type*} [Group H] [Finite H] {P N : Subgroup H} (hP : IsPGroup 2 P)
    (hNP : N ≤ P) (hNn : P ≤ Subgroup.normalizer (N : Set H)) (hNne : N ≠ ⊥) :
    ∃ z ∈ N, orderOf z = 2 ∧ ∀ x ∈ P, z * x = x * z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPn : (N.subgroupOf P).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hNn
  have hN'ne : N.subgroupOf P ≠ ⊥ := by
    intro h
    apply hNne
    rw [← Subgroup.map_subgroupOf_eq_of_le hNP, h, Subgroup.map_bot]
  have hLne : N.subgroupOf P ⊓ Subgroup.center ↥P ≠ ⊥ :=
    CFSG.GroupTheory.CoprimeActionSupport.NormalPSubgroupMeetsCenter.inf_center_ne_bot hP
      (N.subgroupOf P) hN'ne
  set L : Subgroup ↥P := N.subgroupOf P ⊓ Subgroup.center ↥P with hL
  have hLP : IsPGroup 2 L := hP.to_subgroup L
  have hLnt : Nontrivial ↥L := (Subgroup.nontrivial_iff_ne_bot L).mpr hLne
  obtain ⟨n, hnpos, hncard⟩ := (hLP.nontrivial_iff_card).mp hLnt
  have h2dvd : 2 ∣ Nat.card ↥L := by
    rw [hncard]
    exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hnpos)
  obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card' (G := ↥L) 2 h2dvd
  refine ⟨((((x : ↥L).val : ↥P)) : H), ?_, ?_, ?_⟩
  · exact Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp x.2).1
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hxord]
  · intro y hy
    have hxcent : ((x : ↥L).val : ↥P) ∈ Subgroup.center ↥P := (Subgroup.mem_inf.mp x.2).2
    have := (Subgroup.mem_center_iff.mp hxcent) ⟨y, hy⟩
    exact (congrArg Subtype.val this).symm

end CFSG.ComponentClassification.GrSLit.L34Sec5S
