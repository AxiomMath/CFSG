module

public import CFSG.Quasithin.Background.A4Defs
public import CFSG.LocalAnalysis.ComponentClassification.Quasisimple
import CFSG.GroupTheory.PCore.OpenTransport
public import CFSG.Foundations.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.LieType.BorelTits.Basic

public section

namespace CFSG.Quasithin.H13.KGRu

open CFSG.Open CFSG.LieType.BorelTits

variable {G : Type} [Group G]

theorem isPGroup_quot_oTwoUpper [Finite G] (X : Subgroup G)
    [((oTwoUpper X).subgroupOf X).Normal] :
    IsPGroup 2 (↥X ⧸ (oTwoUpper X).subgroupOf X) := by
  intro q
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper X c.2
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simpa using hk

section Central

variable {Y Q : Type} [Group Y] [Group Q] (φ : Y →* Q)

theorem mem_centralizer_of_odd (hker : φ.ker ≤ Subgroup.center Y) (hker2 : IsPGroup 2 φ.ker)
    {y g : Y} (hg : φ g * φ y = φ y * φ g) (hodd : Odd (orderOf g)) :
    g * y = y * g := by
  obtain ⟨c, hc⟩ : ∃ c, c = g * y * g⁻¹ * y⁻¹ := ⟨_, rfl⟩
  have hcK : c ∈ φ.ker := by
    rw [MonoidHom.mem_ker, hc, map_mul, map_mul, map_mul, map_inv, map_inv, hg]
    group
  have hcZ := hker hcK
  have hgy : g * y * g⁻¹ = c * y := by rw [hc]; group
  have hpow : ∀ n : ℕ, g ^ n * y * (g ^ n)⁻¹ = c ^ n * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc g ^ (n + 1) * y * (g ^ (n + 1))⁻¹ = g * (g ^ n * y * (g ^ n)⁻¹) * g⁻¹ := by
            rw [pow_succ']; group
        _ = g * (c ^ n * y) * g⁻¹ := by rw [ih]
        _ = c ^ n * (g * y * g⁻¹) := by
            rw [show g * (c ^ n * y) * g⁻¹ = (g * c ^ n * g⁻¹) * (g * y * g⁻¹) by group,
              show g * c ^ n * g⁻¹ = c ^ n by
                rw [Subgroup.mem_center_iff.mp (pow_mem hcZ n) g]; group]
        _ = c ^ (n + 1) * y := by rw [hgy, pow_succ, mul_assoc]
  have hcn : c ^ orderOf g = 1 := by
    have := hpow (orderOf g)
    rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at this
    exact (mul_eq_right.mp this.symm)
  obtain ⟨k, hk⟩ := hker2 ⟨c, hcK⟩
  have hc2 : c ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h1 : orderOf c = 1 := Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hcn)
      (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)))
    (orderOf_dvd_of_pow_eq_one hc2)
  have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
  calc g * y = c * (y * g) := by rw [hc]; group
    _ = y * g := by rw [hc1, one_mul]

theorem oTwoUpper_centralizer_map (hφs : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center Y) (hker2 : IsPGroup 2 φ.ker) (y : Y) :
    oTwoUpper (Subgroup.centralizer ({φ y} : Set Q)) =
      (oTwoUpper (Subgroup.centralizer ({y} : Set Y))).map φ := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro x ⟨hxC, hodd⟩
    obtain ⟨g, rfl, hgo⟩ := exists_odd_preimage φ hφs hker2 hodd
    have hgC : g ∈ Subgroup.centralizer ({y} : Set Y) := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact mem_centralizer_of_odd φ hker hker2
        (Subgroup.mem_centralizer_singleton_iff.mp hxC) hgo
    exact ⟨g, mem_oTwoUpper_of_odd hgC hgo, rfl⟩
  · rw [Subgroup.map_le_iff_le_comap]
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨hgC, hodd⟩
    refine mem_oTwoUpper_of_odd ?_ (hodd.of_dvd_nat (orderOf_map_dvd φ g))
    rw [Subgroup.mem_centralizer_singleton_iff] at hgC ⊢
    exact hgC.map φ

theorem nonempty_quot_map_equiv [Finite Y] [Finite Q] (hker2 : IsPGroup 2 φ.ker) (B : Subgroup Y) :
    Nonempty (↥(B.map φ) ⧸ CFSG.pCore 2 ↥(B.map φ) ≃* ↥B ⧸ CFSG.pCore 2 ↥B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ψ : ↥B →* ↥(B.map φ) ⧸ CFSG.pCore 2 ↥(B.map φ) :=
    (QuotientGroup.mk' _).comp (φ.subgroupMap B) with hψ
  have hψs : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective _).comp (φ.subgroupMap_surjective B)
  have hKB : B ⊓ φ.ker ≤ pCoreOf 2 B :=
    le_pCoreOf_of_le_normalizer 2 inf_le_left
      (fun b hb => mem_normalizer_inf_of (Subgroup.le_normalizer hb)
        (by rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; exact Subgroup.mem_top b))
      (hker2.to_le inf_le_right)
  have hψk : ψ.ker = CFSG.pCore 2 ↥B := by
    ext b
    rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, ← subgroupOf_pCoreOf_eq, ← subgroupOf_pCoreOf_eq,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, pCoreOf_map_eq φ hker2 B]
    constructor
    · rintro ⟨p, hp, hpb⟩
      have hm : p⁻¹ * b ∈ B ⊓ φ.ker := by
        refine Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem (pCoreOf_le 2 B hp)) b.2, ?_⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, hpb]
        exact inv_mul_cancel _
      have := mul_mem hp (hKB hm)
      rwa [mul_inv_cancel_left] at this
    · intro hb
      exact ⟨b, hb, rfl⟩
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective ψ hψs).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hψk)⟩

end Central

end CFSG.Quasithin.H13.KGRu
