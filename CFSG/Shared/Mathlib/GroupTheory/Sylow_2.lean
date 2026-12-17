module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.GroupTheory.GroupAction.Ring

namespace CFSG.KC.A8Part
variable {G : Type*} [Group G] [Finite G]

public theorem exists_conj_le {p : ℕ} [Fact p.Prime] {A S P : Subgroup G} (hSA : S ≤ A)
    (hS : Nat.card S = p ^ (Nat.card A).factorization p) (hPA : P ≤ A) (hP : IsPGroup p P) :
    ∃ g ∈ A, ∀ z ∈ P, g * z * g⁻¹ ∈ S := by
  have hS' : Nat.card (S.subgroupOf A) = p ^ (Nat.card A).factorization p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSA).toEquiv, hS]
  let S' : Sylow p A := Sylow.ofCard _ hS'
  have hP' : IsPGroup p (P.subgroupOf A) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPA).symm
  obtain ⟨Q, hQ⟩ := hP'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A Q S'
  refine ⟨(g : G), g.2, fun z hz => ?_⟩
  have h1 : (⟨z, hPA hz⟩ : A) ∈ (Q : Subgroup A) := hQ (Subgroup.mem_subgroupOf.mpr hz)
  have h2 : g * ⟨z, hPA hz⟩ * g⁻¹ ∈ ((g • Q : Sylow p A) : Subgroup A) := by
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact ⟨_, h1, rfl⟩
  rw [hg, Sylow.coe_ofCard] at h2
  exact Subgroup.mem_subgroupOf.mp h2

end CFSG.KC.A8Part

namespace CFSG

public theorem sylow_card_of {K : Type*} [Group K] [Finite K] {p n m : ℕ} [hp : Fact p.Prime]
    (hK : Nat.card K = p ^ n * m) (hm : ¬p ∣ m) (P : Sylow p K) : Nat.card P = p ^ n := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [P.card_eq_multiplicity, hK, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hm0,
    add_apply, Nat.factorization_pow, smul_apply, hp.out.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hm, smul_eq_mul, mul_one, add_zero]

end CFSG

namespace CFSG.StandardType.GGFF.Setting
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_closure {S : Set G} {T : Subgroup G} {n : G}
    (h : ∀ s ∈ S, n * s * n⁻¹ ∈ T) {x : G} (hx : x ∈ Subgroup.closure S) :
    n * x * n⁻¹ ∈ T := by
  have hle : Subgroup.closure S ≤ T.comap (MulAut.conj n).toMonoidHom :=
    (Subgroup.closure_le (T.comap (MulAut.conj n).toMonoidHom)).mpr fun s hs => by
      simpa only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe,
        _root_.MonoidHom.coe_ofClass, MulAut.conj_apply] using h s hs
  simpa only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe,
    _root_.MonoidHom.coe_ofClass, MulAut.conj_apply] using hle hx

end CFSG.StandardType.GGFF.Setting

namespace CFSG.RankThree.PartTwo.Sec4.Item434AltPerm
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem card_le_of_isPGroup {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H) :
    Nat.card H ≤ p ^ (Nat.card G).factorization p := by
  obtain ⟨P, hP⟩ := hH.exists_le_sylow
  have h1 := Subgroup.card_le_of_le hP
  rwa [Sylow.card_eq_multiplicity] at h1

end CFSG.RankThree.PartTwo.Sec4.Item434AltPerm

namespace CFSG.Sp43

public theorem getElem!_eq {xs : Array ℕ} {t : ℕ} (ht : t < xs.size) : xs[t]! = xs[t] :=
  getElem!_pos xs t ht

end CFSG.Sp43

namespace CFSG.GH74.GLS.Bg.L1621
open Subgroup
variable {X : Type*} [Group X]

public theorem mem_smul_sylow (P : Sylow 2 X) (g y : X) :
    y ∈ ((g • P : Sylow 2 X) : Subgroup X) ↔ g⁻¹ * y * g ∈ (P : Subgroup X) := by
  rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end CFSG.GH74.GLS.Bg.L1621

namespace CFSG.ComponentClassification.SolMax.NineE32
open Subgroup
open scoped Pointwise
variable {X : Type} [Group X]

public theorem exists_conj_le_of_card [Finite X] {P A B : Subgroup X} (hAP : A ≤ P)
    (hA : Nat.card A = 2 ^ (Nat.card P).factorization 2) (hBP : B ≤ P) (hB : IsPGroup 2 B) :
    ∃ c ∈ P, ∀ b ∈ B, c * b * c⁻¹ ∈ A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set A' : Subgroup P := A.subgroupOf P with hA'def
  have hA' : Nat.card A' = 2 ^ (Nat.card P).factorization 2 := by
    rw [← hA]
    exact Nat.card_congr (subgroupOfEquivOfLe hAP).toEquiv
  have hB' : IsPGroup 2 (B.subgroupOf P) := hB.of_equiv (subgroupOfEquivOfLe hBP).symm
  obtain ⟨S, hS⟩ := hB'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P S (Sylow.ofCard A' hA')
  have h1 : MulAut.conj g • (S : Subgroup P) = A' := by
    rw [← Sylow.coe_subgroup_smul, hg, Sylow.coe_ofCard]
  refine ⟨g, g.2, fun b hb => ?_⟩
  have hbS : (⟨b, hBP hb⟩ : P) ∈ (S : Subgroup P) := hS (mem_subgroupOf.mpr hb)
  have h2 := smul_mem_pointwise_smul _ (MulAut.conj g) (S : Subgroup P) hbS
  rw [h1, MulAut.smul_def, MulAut.conj_apply, hA'def, mem_subgroupOf] at h2
  simpa using h2

end CFSG.ComponentClassification.SolMax.NineE32

namespace CFSG.KC.A8Part
variable {G : Type*} [Group G] [Finite G]

public theorem exists_le_card_pow {p n : ℕ} [Fact p.Prime] {N : Subgroup G}
    (h : p ^ n ∣ Nat.card N) : ∃ K ≤ N, Nat.card K = p ^ n := by
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := N) p h
  refine ⟨K.map N.subtype, Subgroup.map_subtype_le K, ?_⟩
  rw [Subgroup.card_map_of_injective N.subtype_injective, hK]

end CFSG.KC.A8Part

namespace CFSG.GH74.GLS.Bg.TwoGroups.L218

public theorem mem_smul_sylow_iff {G : Type} [Group G] {p : ℕ} (P : Sylow p G) (g x : G) :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end CFSG.GH74.GLS.Bg.TwoGroups.L218

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
open Subgroup
variable {p : ℕ} {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem mem_sylow_iff {K : Subgroup Y} {Q : Subgroup Y} {P : Sylow p K}
    (hP : (P : Subgroup K).map K.subtype = Q ⊓ K) (k : K) : k ∈ (P : Subgroup K) ↔ (k : Y) ∈ Q := by
  constructor
  · intro hk
    have : (k : Y) ∈ (P : Subgroup K).map K.subtype := mem_map_of_mem _ hk
    rw [hP] at this
    exact this.1
  · intro hk
    have : (k : Y) ∈ Q ⊓ K := ⟨hk, k.2⟩
    rw [← hP] at this
    obtain ⟨k', hk', hkk'⟩ := this
    rwa [← Subtype.ext hkk']

end CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
