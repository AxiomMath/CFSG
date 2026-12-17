module

public import CFSG.Quasithin.Background.A1cTransfer
public import CFSG.LieType.BorelTits.Basic

public section

namespace CFSG.Quasithin

open CFSG.Open

universe u

variable {G : Type u} [Group G]

namespace B2F

theorem exists_odd_pow_eq [Finite G] (x j : G) (hx : Odd (orderOf x)) :
    ∃ e : ℕ, x ^ e = x ∧ Odd (orderOf (j ^ e)) := by
  obtain ⟨a, b, hb, hN⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := G)).ne'
  have hcop : Nat.Coprime (2 ^ a) (orderOf x) := (Nat.coprime_two_left.2 hx).pow_left a
  obtain ⟨e, he0, he1⟩ := Nat.chineseRemainder hcop 0 1
  have he1' : e % orderOf x = 1 % orderOf x := he1
  refine ⟨e, ?_, ?_⟩
  · calc x ^ e = x ^ (e % orderOf x) := (pow_mod_orderOf x e).symm
      _ = x ^ (1 % orderOf x) := by rw [he1']
      _ = x ^ 1 := pow_mod_orderOf x 1
      _ = x := pow_one x
  · obtain ⟨s, hs⟩ := (Nat.modEq_zero_iff_dvd).1 he0
    have h1 : (j ^ e) ^ b = 1 := by
      rw [← pow_mul, hs, show 2 ^ a * s * b = Nat.card G * s by rw [hN]; ring, pow_mul,
        pow_card_eq_one', one_pow]
    exact Odd.of_dvd_nat hb (orderOf_dvd_of_pow_eq_one h1)

theorem mem_of_odd_orderOf_mul {I : Subgroup G} {i o : G} (hi : i ∈ I)
    (ho : o ∈ Subgroup.normalizer (I : Set G)) (ho2 : ∃ a : ℕ, o ^ 2 ^ a = 1)
    (hx : Odd (orderOf (i * o))) : i * o ∈ I := by
  obtain ⟨a, ha⟩ := ho2
  obtain ⟨j, hj, h⟩ := GroupTheory.CoprimeActionSupport.exists_pow_eq_mul_pow hi ho (2 ^ a)
  rw [ha, mul_one] at h
  exact mem_of_pow_two_mem hx (n := a) (h ▸ hj)

theorem pResidualOf_top_eq_closure_odd [Finite G] :
    pResidualOf 2 (⊤ : Subgroup G) = Subgroup.closure {x : G | Odd (orderOf x)} := by
  set K := Subgroup.closure {x : G | Odd (orderOf x)} with hK
  have : K.Normal := normal_closure_odd
  apply le_antisymm
  · have h1 : pResidual 2 (⊤ : Subgroup G) ≤ K.comap (⊤ : Subgroup G).subtype := by
      refine pResidual_le fun x => ?_
      obtain ⟨k, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos (x : G)).ne'
      refine ⟨k, Subgroup.mem_comap.2 (Subgroup.subset_closure ?_)⟩
      show Odd (orderOf ((x : G) ^ 2 ^ k))
      rw [orderOf_pow_of_dvd (by positivity) ⟨m, hk⟩, hk]
      simpa using hm
    exact (Subgroup.map_mono h1).trans (Subgroup.map_comap_le _ _)
  · rw [Subgroup.closure_le]
    intro x hx
    refine Subgroup.mem_map.2 ⟨⟨x, Subgroup.mem_top x⟩, ?_, rfl⟩
    rw [pResidual, Subgroup.mem_iInf]
    intro N
    rw [Subgroup.mem_iInf]
    intro hN
    rw [Subgroup.mem_iInf]
    intro hpow
    obtain ⟨k, hk⟩ := hpow ⟨x, Subgroup.mem_top x⟩
    refine mem_of_pow_two_mem ?_ hk
    rw [← Subgroup.orderOf_coe]
    exact hx

theorem normal_pResidualOf_top [Finite G] : (pResidualOf 2 (⊤ : Subgroup G)).Normal := by
  rw [pResidualOf_top_eq_closure_odd]
  exact normal_closure_odd

theorem mem_pResidualOf_top_of_odd [Finite G] {x : G} (hx : Odd (orderOf x)) :
    x ∈ pResidualOf 2 (⊤ : Subgroup G) := by
  rw [pResidualOf_top_eq_closure_odd]
  exact Subgroup.subset_closure hx

end B2F

instance instNormalOpenPCore (r : ℕ) (L : Type*) [Group L] : (CFSG.Open.pCore r L).Normal :=
  CFSG.LieType.BorelTits.pCore_normal r

@[expose] noncomputable def oTwoPhi (L : Subgroup G) : Subgroup G :=
  ((frattini (↥L ⧸ CFSG.Open.pCore 2 ↥L)).comap
    (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥L))).map L.subtype

namespace B2F

theorem exists_mul_of_le_sup_oTwoPhi [Finite G] {L K : Subgroup G} (hKL : K ≤ L)
    (h : L ≤ K ⊔ oTwoPhi L) : ∀ l ∈ L, ∃ k ∈ K, ∃ o ∈ pCoreOf 2 L, l = k * o := by
  intro l hl
  set P : Subgroup ↥L := CFSG.Open.pCore 2 ↥L with hP
  have hsurj : Function.Surjective (QuotientGroup.mk' P) := QuotientGroup.mk'_surjective P
  set F : Subgroup ↥L := (frattini (↥L ⧸ P)).comap (QuotientGroup.mk' P) with hF
  have h1 : K.subgroupOf L ⊔ F = ⊤ := by
    apply Subgroup.map_injective L.subtype_injective
    rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hKL, Subgroup.map_top,
      Subgroup.range_subtype]
    exact le_antisymm (sup_le hKL (Subgroup.map_subtype_le _)) h
  have h2 : (K.subgroupOf L).map (QuotientGroup.mk' P) ⊔ frattini (↥L ⧸ P) = ⊤ := by
    have h3 := congrArg (Subgroup.map (QuotientGroup.mk' P)) h1
    rwa [Subgroup.map_sup, hF, Subgroup.map_comap_eq_self_of_surjective hsurj, Subgroup.map_top,
      MonoidHom.range_eq_top.2 hsurj] at h3
  have h3 : (K.subgroupOf L).map (QuotientGroup.mk' P) = ⊤ := frattini_nongenerating h2
  have h4 : QuotientGroup.mk' P ⟨l, hl⟩ ∈ (K.subgroupOf L).map (QuotientGroup.mk' P) := by
    rw [h3]
    exact Subgroup.mem_top _
  obtain ⟨k, hk, hkl⟩ := Subgroup.mem_map.1 h4
  have h5 : k⁻¹ * ⟨l, hl⟩ ∈ P := QuotientGroup.eq.1 hkl
  refine ⟨k, Subgroup.mem_subgroupOf.1 hk, ((k⁻¹ * ⟨l, hl⟩ : ↥L) : G),
    Subgroup.mem_map.2 ⟨k⁻¹ * ⟨l, hl⟩, h5, rfl⟩, ?_⟩
  simp

end B2F

end CFSG.Quasithin
