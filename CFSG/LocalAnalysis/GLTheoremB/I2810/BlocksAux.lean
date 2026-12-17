module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

open scoped commutatorElement Pointwise

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.BlocksAux

section Basic
variable {X : Type*} [Group X]

theorem odd_trivial {z : X} (hz : Odd (orderOf z)) {P Q : Subgroup X} (hP : IsPGroup 2 ↥P)
    (hQP : Q ≤ P) (hzQ : ∀ q ∈ Q, z * q * z⁻¹ = q)
    (hzPQ : ∀ x ∈ P, ⁅z, x⁆ ∈ Q) : ∀ x ∈ P, z * x * z⁻¹ = x := by
  intro x hx
  have hcQ : ⁅z, x⁆ ∈ Q := hzPQ x hx
  have hzx : z * x * z⁻¹ = ⁅z, x⁆ * x := by
    simp only [commutatorElement_def]; group
  have hzc : z * ⁅z, x⁆ * z⁻¹ = ⁅z, x⁆ := hzQ _ hcQ
  have key : ∀ n : ℕ, z ^ n * x * (z ^ n)⁻¹ = ⁅z, x⁆ ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : z ^ (n + 1) * x * (z ^ (n + 1))⁻¹ = z * (z ^ n * x * (z ^ n)⁻¹) * z⁻¹ := by
        rw [pow_succ']; group
      rw [h1, ih]
      have h2 : z * (⁅z, x⁆ ^ n * x) * z⁻¹ = (z * ⁅z, x⁆ * z⁻¹) ^ n * (z * x * z⁻¹) := by
        have := (MulAut.conj z).map_mul (⁅z, x⁆ ^ n) x
        have h3 := map_pow (MulAut.conj z) ⁅z, x⁆ n
        simp
      rw [h2, hzc, hzx, pow_succ, mul_assoc]
  have hm : z ^ orderOf z = 1 := pow_orderOf_eq_one z
  have hc1 : ⁅z, x⁆ ^ orderOf z = 1 := by
    have := key (orderOf z)
    rw [hm] at this
    simp only [one_mul, inv_one, mul_one] at this
    exact (mul_eq_right.1 this.symm)
  have hcP : ⁅z, x⁆ ∈ P := hQP hcQ
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hP) ⟨⁅z, x⁆, hcP⟩
  have hord : orderOf ⁅z, x⁆ = 2 ^ k := by
    rw [← hk, Subgroup.orderOf_mk]
  have hdvd : orderOf ⁅z, x⁆ ∣ orderOf z := orderOf_dvd_of_pow_eq_one hc1
  have hk0 : k = 0 := by
    by_contra hne
    have h2 : 2 ∣ orderOf ⁅z, x⁆ := by
      rw [hord]; exact dvd_pow_self 2 hne
    have := (h2.trans hdvd)
    exact (Nat.not_even_iff_odd.2 hz) (even_iff_two_dvd.2 this)
  have hone : ⁅z, x⁆ = 1 := by
    rw [← orderOf_eq_one_iff, hord, hk0, pow_zero]
  rw [hzx, hone, one_mul]


theorem three_subgroups_mod {X' Y Z N : Subgroup X}
    (hX : X' ≤ Subgroup.normalizer (N : Set X)) (hY : Y ≤ Subgroup.normalizer (N : Set X))
    (hZ : Z ≤ Subgroup.normalizer (N : Set X)) (h1 : ⁅⁅X', Y⁆, Z⁆ ≤ N) (h2 : ⁅⁅Y, Z⁆, X'⁆ ≤ N) :
    ⁅⁅Z, X'⁆, Y⁆ ≤ N := by
  set M := Subgroup.normalizer (N : Set X)
  have hN : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer Subgroup.le_normalizer).mpr le_rfl
  set π := QuotientGroup.mk' (N.subgroupOf M)
  have hmap : ∀ A B C : Subgroup X, A ≤ M → B ≤ M → C ≤ M →
      ⁅⁅A, B⁆, C⁆ = (⁅⁅A.subgroupOf M, B.subgroupOf M⁆, C.subgroupOf M⁆).map M.subtype := by
    intro A B C hA hB hC
    rw [Subgroup.map_commutator, Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
      Subgroup.map_subgroupOf_eq_of_le hB, Subgroup.map_subgroupOf_eq_of_le hC]
  have key : ∀ A B C : Subgroup X, A ≤ M → B ≤ M → C ≤ M →
      (⁅⁅A, B⁆, C⁆ ≤ N ↔ ⁅⁅(A.subgroupOf M).map π, (B.subgroupOf M).map π⁆,
        (C.subgroupOf M).map π⁆ = ⊥) := by
    intro A B C hA hB hC
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk', hmap A B C hA hB hC]
    constructor
    · intro h x hx
      exact Subgroup.mem_subgroupOf.mpr (h ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (h hx)
  rw [key X' Y Z hX hY hZ] at h1
  rw [key Y Z X' hY hZ hX] at h2
  rw [key Z X' Y hZ hX hY]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

theorem comm_le_comm_comm {G K A : Subgroup X} (hK : ⁅K, K⁆ = K) (hKG : K ≤ G) (hAG : A ≤ G)
    (hGK : G ≤ Subgroup.normalizer (K : Set X)) (hGA : G ≤ Subgroup.normalizer (A : Set X)) :
    ⁅K, A⁆ ≤ ⁅⁅A, K⁆, K⁆ := by
  have hGAK : G ≤ Subgroup.normalizer (⁅A, K⁆ : Subgroup X) := le_normalizer_commutator hGA hGK
  have hGN : G ≤ Subgroup.normalizer (⁅⁅A, K⁆, K⁆ : Subgroup X) :=
    le_normalizer_commutator hGAK hGK
  have h1 : ⁅⁅K, A⁆, K⁆ ≤ ⁅⁅A, K⁆, K⁆ := by
    rw [Subgroup.commutator_comm K A]
  have h3 := three_subgroups_mod (X' := K) (Y := A) (Z := K) (N := ⁅⁅A, K⁆, K⁆)
    (hKG.trans hGN) (hAG.trans hGN) (hKG.trans hGN) h1 le_rfl
  rwa [hK] at h3


theorem exists_hom_of_prod {M : Type*} [Group M] {U Y V' : Subgroup X}
    (hYU : Y ≤ U) (hVU : V' ≤ U) (hdec : ∀ u ∈ U, ∃ y ∈ Y, ∃ v ∈ V', u = y * v)
    (hc : ∀ y ∈ Y, ∀ v ∈ V', y * v = v * y) (θ : ↥Y →* M)
    (hθ : ∀ y : ↥Y, (y : X) ∈ V' → θ y = 1) :
    ∃ Φ : ↥U →* M, (∀ y : ↥Y, Φ (Subgroup.inclusion hYU y) = θ y) ∧
      ∀ v : ↥V', Φ (Subgroup.inclusion hVU v) = 1 := by
  classical
  have hwd : ∀ y y' : ↥Y, ∀ v v' : ↥V', (y : X) * v = (y' : X) * v' → θ y = θ y' := by
    intro y y' v v' hyv
    have h1 : (y' : X)⁻¹ * y = v' * (v : X)⁻¹ := by
      calc (y' : X)⁻¹ * y = (y' : X)⁻¹ * (y * v) * (v : X)⁻¹ := by group
        _ = (y' : X)⁻¹ * (y' * v') * (v : X)⁻¹ := by rw [hyv]
        _ = v' * (v : X)⁻¹ := by group
    have h2 : θ (y'⁻¹ * y) = 1 := hθ _ (by
      show ((y'⁻¹ * y : ↥Y) : X) ∈ V'
      rw [Subgroup.coe_mul, Subgroup.coe_inv, h1]
      exact V'.mul_mem v'.2 (V'.inv_mem v.2))
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  let ψ : ↥U → ↥Y := fun u =>
    ⟨(hdec u u.2).choose, (hdec u u.2).choose_spec.1⟩
  let ψv : ∀ u : ↥U, ↥V' := fun u =>
    ⟨(hdec u u.2).choose_spec.2.choose, (hdec u u.2).choose_spec.2.choose_spec.1⟩
  have hψ : ∀ u : ↥U, (u : X) = (ψ u : X) * (ψv u : X) := fun u =>
    (hdec u u.2).choose_spec.2.choose_spec.2
  have hψ' : ∀ (u : ↥U) (y : ↥Y) (v : ↥V'), (u : X) = (y : X) * v → θ (ψ u) = θ y := by
    intro u y v huv
    exact hwd _ _ (ψv u) v ((hψ u).symm.trans huv)
  refine ⟨
    { toFun := fun u => θ (ψ u)
      map_one' := ?_
      map_mul' := ?_ }, ?_, ?_⟩
  · have := hψ' 1 1 1 (by simp)
    rw [this, map_one]
  · intro u u'
    have e1 : ((u * u' : ↥U) : X) = ((ψ u * ψ u' : ↥Y) : X) * ((ψv u * ψv u' : ↥V') : X) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, hψ u, hψ u']
      have := hc (ψ u') (ψ u').2 (ψv u) (ψv u).2
      calc (ψ u : X) * ψv u * ((ψ u' : X) * ψv u') = (ψ u : X) * ((ψv u : X) * (ψ u' : X)) * ψv u' := by
            group
        _ = (ψ u : X) * (((ψ u' : X) * (ψv u : X))) * ψv u' := by rw [this]
        _ = _ := by group
    have := hψ' (u * u') (ψ u * ψ u') (ψv u * ψv u') e1
    simp only [this, map_mul]
  · intro y
    have := hψ' (Subgroup.inclusion hYU y) y 1 (by simp)
    simpa using this
  · intro v
    have := hψ' (Subgroup.inclusion hVU v) 1 v (by simp)
    simpa using this

end Basic

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.BlocksAux
