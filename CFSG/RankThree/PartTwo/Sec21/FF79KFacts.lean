module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF79

@[expose] def FF79KAutL5 : Prop :=
  ∀ φ : MulAut (GL (Fin 5) (ZMod 2)), φ * φ = 1 →
    ∀ y₁ y₂ ρ : GL (Fin 5) (ZMod 2), orderOf y₁ = 3 → orderOf y₂ = 3 → y₁ * y₂ = y₂ * y₁ →
      y₂ ∉ Subgroup.zpowers y₁ → orderOf ρ = 5 → ρ * (y₁ * y₂) = (y₁ * y₂) * ρ →
      φ y₁ = y₁ → φ y₂ = y₂ → φ ρ = ρ → φ = 1

@[expose] def FF79KTransvL5 : Prop :=
  ∀ s y z : GL (Fin 5) (ZMod 2), orderOf s = 2 → orderOf y = 3 →
    7 ∣ Nat.card ↥(Subgroup.centralizer ({y} : Set (GL (Fin 5) (ZMod 2)))) →
    s * y * s⁻¹ = y⁻¹ → orderOf z = 3 → z * y = y * z → z ∉ Subgroup.zpowers y → s * z = z * s →
    ∀ R : Subgroup (GL (Fin 5) (ZMod 2)), IsPGroup 2 R →
      R ≤ Subgroup.centralizer ({s} : Set (GL (Fin 5) (ZMod 2))) →
      (∀ g ∈ Subgroup.centralizer ({s} : Set (GL (Fin 5) (ZMod 2))), ∀ r ∈ R, g * r * g⁻¹ ∈ R) →
      ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ * r₂ * r₁⁻¹ * r₂⁻¹ ∈ Subgroup.zpowers s

@[expose] def FF79KCentL3 : Prop :=
  ∀ s y : GL (Fin 3) (ZMod 2), orderOf s = 2 → y * s = s * y → y ^ 2 = 1 ∨ y ^ 2 = s

@[expose] def FF79KCentA5 : Prop :=
  ∀ w g : alternatingGroup (Fin 5), orderOf w = 3 → g * w = w * g → g ∈ Subgroup.zpowers w

end CFSG.RankThree.PartTwo.Sec21.FF79

end

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_zpow_of_comm_A5 (hA5 : FF79KCentA5) {K : Subgroup G}
    (e : K ≃* alternatingGroup (Fin 5)) {w k : G} (hw : w ∈ K) (hk : k ∈ K)
    (ho : orderOf w = 3) (hc : k * w = w * k) : ∃ n : ℤ, k = w ^ n := by
  have ho' : orderOf (e ⟨w, hw⟩) = 3 := by
    rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk]; exact ho
  have hc' : e ⟨k, hk⟩ * e ⟨w, hw⟩ = e ⟨w, hw⟩ * e ⟨k, hk⟩ := by
    rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext hc
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hA5 _ _ ho' hc')
  refine ⟨n, ?_⟩
  have : (⟨k, hk⟩ : K) = (⟨w, hw⟩ : K) ^ n := e.injective (by rw [map_zpow]; exact hn.symm)
  simpa using congrArg Subtype.val this

end CFSG.RankThree.PartTwo.Sec21.FF79
