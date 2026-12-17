module

public import CFSG.LieType.BorelTits.Flag
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Quasithin.H13.Ch9.Sp4B

open Matrix
open scoped MatrixGroups

variable {K : Type} [Field K]

@[expose] noncomputable def slRep : SL(2, K) →* Module.End K (Fin 2 → K) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) K)
  map_one' := by
    rw [Matrix.SpecialLinearGroup.coe_one, mulVecLin_one]
    rfl
  map_mul' g h := by
    rw [Matrix.SpecialLinearGroup.coe_mul, mulVecLin_mul]
    rfl

theorem slRep_apply (g : SL(2, K)) (v : Fin 2 → K) :
    slRep g v = (g : Matrix (Fin 2) (Fin 2) K) *ᵥ v :=
  rfl

theorem eq_bot_of_isPGroup_two [Finite K] [CharP K 2] {N : Subgroup SL(2, K)}
    (hN : IsPGroup 2 N) (hnorm : ∀ m : SL(2, K), ∀ n ∈ N, m * n * m⁻¹ ∈ N) : N = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv0, hv⟩ := CFSG.LieType.BorelTits.exists_fixed_ne_zero (slRep (K := K)) 2 N hN
  have hfix : ∀ n ∈ N, ∀ u : Fin 2 → K, (n : Matrix (Fin 2) (Fin 2) K) *ᵥ u = u := by
    intro n hn u
    by_cases hu : u = 0
    · rw [hu, mulVec_zero]
    obtain ⟨m, hm⟩ := CFSG.exists_sl2_mulVec_eq hv0 hu
    have h1 : slRep (m⁻¹ * n * m) v = v := hv _ (by simpa using hnorm m⁻¹ n hn)
    rw [slRep_apply] at h1
    calc (n : Matrix (Fin 2) (Fin 2) K) *ᵥ u
        = (n : Matrix (Fin 2) (Fin 2) K) *ᵥ ((m : Matrix (Fin 2) (Fin 2) K) *ᵥ v) := by rw [hm]
      _ = ((m * (m⁻¹ * n * m) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) *ᵥ v := by
          rw [show m * (m⁻¹ * n * m) = n * m by group, Matrix.SpecialLinearGroup.coe_mul,
            mulVec_mulVec]
      _ = (m : Matrix (Fin 2) (Fin 2) K) *ᵥ
            (((m⁻¹ * n * m : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) *ᵥ v) := by
          rw [Matrix.SpecialLinearGroup.coe_mul (A := m), mulVec_mulVec]
      _ = u := by rw [h1, hm]
  rw [eq_bot_iff]
  intro n hn
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one]
  ext i j
  have h := congrFun (hfix n hn (Pi.single j 1)) i
  simpa [mulVec_single, Matrix.one_apply, Pi.single_apply] using h

theorem surjective_of_isPGroup_ker {G H : Type*} [Group G] [Group H] [Finite H] {L : Subgroup G}
    {c : ℕ} (hL : ∀ N : Subgroup G, N ≤ L → L ≤ Subgroup.normalizer (N : Set G) →
      IsPGroup 2 N → c ≤ N.relIndex L)
    (f : ↥L →* H) (hker : IsPGroup 2 f.ker) (hH : Nat.card H ≤ c) : Function.Surjective f := by
  set N := f.ker.map L.subtype with hN
  have hNL : N ≤ L := by
    rw [hN]
    exact Subgroup.map_subtype_le _
  have hLN : L ≤ Subgroup.normalizer (N : Set G) := by
    have h := Subgroup.le_normalizer_map (H := f.ker) L.subtype
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at h
    exact h
  have hidx := hL N hNL hLN (hker.map L.subtype)
  have hrel : N.relIndex L = f.ker.index := by
    rw [Subgroup.relIndex, hN, ← Subgroup.comap_subtype,
      Subgroup.comap_map_eq_self_of_injective L.subtype_injective]
  rw [hrel, Subgroup.index_ker] at hidx
  rw [← MonoidHom.range_eq_top]
  apply Subgroup.eq_top_of_card_eq
  exact le_antisymm (Subgroup.card_le_card_group _) (hH.trans hidx)

end CFSG.Quasithin.H13.Ch9.Sp4B
